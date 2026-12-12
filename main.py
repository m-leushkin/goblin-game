"""Сервер рекордов для игры «Свиньи на хвосте» (FastAPI + PostgreSQL).

Запуск:  uvicorn main:app --host 127.0.0.1 --port 8000 --reload
Зависимости: fastapi, uvicorn, psycopg2-binary

Настройки через переменные окружения:
  DATABASE_URL     (обязательно) строка подключения к PostgreSQL,
                   например postgresql://user:pass@host:5432/dbname
  ALLOWED_ORIGINS  адреса игры через запятую, например https://ник.github.io
                   (по умолчанию * — разрешено всем)
  ADMIN_NICK       ник админа (защищён паролем); пусто — админ-режим выключен
  ADMIN_PASS       пароль админа; пусто — админ-режим выключен

Таблица лидеров: лучший результат каждого обычного игрока (имя без учёта регистра),
сортировка по очкам (убывание), при равных очках — по дистанции (убывание),
при равных и очках, и дистанции — кто раньше (меньший id).
Админ в нумерацию мест не входит: его запись возвращается первой с is_admin/is_pinned.

GET /api/scores?period=all|week[&limit=N] — за всё время (по умолчанию) или за последние 7 дней;
без limit возвращаются ВСЕ обычные игроки.
POST /api/scores — результат; с player_id у игрока ровно одна строка (ник и лучший результат обновляются).
POST /api/player/rename — {"player_id", "new_nick"[, "old_nick"]}: смена ника в той же строке.
DELETE /api/admin/scores/{id}[?all=true] — удаление записи обычного игрока (только админ).
"""
import hashlib
import hmac
import math
import os
import re
import time
from collections import defaultdict, deque
from contextlib import contextmanager
from datetime import datetime, timedelta, timezone
from pathlib import Path
from typing import Optional

import psycopg2
from psycopg2.extras import RealDictCursor
from psycopg2.pool import ThreadedConnectionPool

from fastapi import FastAPI, Header, HTTPException, Query, Request
from fastapi.middleware.cors import CORSMiddleware
from fastapi.responses import FileResponse, JSONResponse
from pydantic import BaseModel, Field

DATABASE_URL = os.getenv("DATABASE_URL", "").strip()
if not DATABASE_URL:
    raise RuntimeError("Не задана переменная окружения DATABASE_URL (строка подключения к PostgreSQL)")
# некоторые хостинги (Heroku, Render) отдают устаревшую схему postgres://
if DATABASE_URL.startswith("postgres://"):
    DATABASE_URL = "postgresql://" + DATABASE_URL[len("postgres://"):]

ORIGINS = [o.strip() for o in os.getenv("ALLOWED_ORIGINS", "*").split(",") if o.strip()]
MAX_SCORE = 1_000_000        # разумный потолок очков за один забег
MAX_DISTANCE = 10_000_000    # потолок пробеганной дистанции
BIGINT_MAX = 2**63 - 1       # предел колонки score (BIGINT) для админа
POSTS_PER_MINUTE = 10        # лимит отправок результатов с одного адреса
MAX_NAME_LEN = 28            # максимальная длина ника после очистки
ADMIN_NICK = os.getenv("ADMIN_NICK", "").strip()
ADMIN_PASS = os.getenv("ADMIN_PASS", "")
ADMIN_TTL = 12 * 3600        # срок жизни админского токена, сек
AUTH_PER_MINUTE = 5          # лимит попыток входа админа с одного адреса

app = FastAPI(title="Свиньи на хвосте — рекорды")

app.add_middleware(
    CORSMiddleware,
    allow_origins=["*"],
    allow_credentials=True,
    allow_methods=["*"],
    allow_headers=["*"],
)


@app.middleware("http")
async def allow_private_network(request: Request, call_next):
    # Chrome просит этот заголовок, когда сайт из интернета обращается к localhost
    response = await call_next(request)
    response.headers["Access-Control-Allow-Private-Network"] = "true"
    return response


_pool = ThreadedConnectionPool(1, 10, DATABASE_URL)


@contextmanager
def db():
    """Соединение из пула; транзакция фиксируется при успехе, откатывается при ошибке."""
    conn = _pool.getconn()
    try:
        with conn:  # commit / rollback
            with conn.cursor(cursor_factory=RealDictCursor) as cur:
                yield cur
    finally:
        _pool.putconn(conn)


def init_db() -> None:
    with db() as cur:
        cur.execute(
            """CREATE TABLE IF NOT EXISTS scores (
                   id        SERIAL PRIMARY KEY,
                   username  TEXT             NOT NULL,
                   score     BIGINT           NOT NULL,
                   distance  DOUBLE PRECISION NOT NULL DEFAULT 0,
                   timestamp TEXT             NOT NULL,
                   ukey      TEXT,
                   player_id TEXT
               )"""
        )
        # миграция для уже существующей таблицы
        cur.execute("ALTER TABLE scores ADD COLUMN IF NOT EXISTS ukey TEXT")
        cur.execute("ALTER TABLE scores ADD COLUMN IF NOT EXISTS player_id TEXT")
        cur.execute("ALTER TABLE scores ADD COLUMN IF NOT EXISTS distance DOUBLE PRECISION NOT NULL DEFAULT 0")
        cur.execute("ALTER TABLE scores ALTER COLUMN score TYPE BIGINT")
        # ключ имени без учёта регистра (casefold корректно работает с кириллицей)
        cur.execute("SELECT id, username FROM scores WHERE ukey IS NULL")
        for row in cur.fetchall():
            cur.execute("UPDATE scores SET ukey = %s WHERE id = %s", (row["username"].casefold(), row["id"]))
        cur.execute("CREATE INDEX IF NOT EXISTS idx_scores_rank ON scores (score DESC, distance DESC, id ASC)")
        cur.execute("CREATE INDEX IF NOT EXISTS idx_scores_ukey ON scores (ukey)")
        cur.execute("CREATE INDEX IF NOT EXISTS idx_scores_player ON scores (player_id)")


init_db()

# Лучший результат каждого обычного игрока (админ исключён):
# очки ↓, при равенстве — дистанция ↓, затем кто раньше (id ↑).
# LIMIT NULL в PostgreSQL означает «без ограничения».
TOP_SQL = """
SELECT id, username, score, distance, timestamp FROM (
    SELECT *, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
    WHERE ukey IS DISTINCT FROM %(admin)s
) t
WHERE rn = 1
ORDER BY score DESC, distance DESC, id ASC
LIMIT %(limit)s
"""

# То же самое, но учитываются только результаты не раньше заданного момента (%(since)s).
# timestamp хранится как ISO-строка UTC одного и того же формата
# (2026-01-31T12:00:00+00:00), поэтому строки сравниваются корректно.
TOP_WEEK_SQL = """
SELECT id, username, score, distance, timestamp FROM (
    SELECT *, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
    WHERE timestamp >= %(since)s AND ukey IS DISTINCT FROM %(admin)s
) t
WHERE rn = 1
ORDER BY score DESC, distance DESC, id ASC
LIMIT %(limit)s
"""

# Место результата среди лучших результатов остальных обычных игроков (админ не считается)
RANK_SQL = """
SELECT COUNT(*) + 1 AS rank FROM (
    SELECT score, distance, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
    WHERE ukey <> %(ukey)s AND ukey IS DISTINCT FROM %(admin)s
) t
WHERE rn = 1
  AND (score > %(score)s OR (score = %(score)s AND distance > %(distance)s))
"""

ADMIN_SQL = """
SELECT id, username, score, distance, timestamp FROM scores
WHERE ukey = %s
ORDER BY score DESC, distance DESC, id ASC
LIMIT 1
"""

_hits: dict[str, deque] = defaultdict(deque)


def rate_limited(ip: str) -> bool:
    now = time.monotonic()
    q = _hits[ip]
    while q and now - q[0] > 60:
        q.popleft()
    if len(q) >= POSTS_PER_MINUTE:
        return True
    q.append(now)
    return False


class ScoreIn(BaseModel):
    username: str = Field(min_length=1, max_length=40)
    score: int = Field(ge=0, le=MAX_SCORE)
    # пробеганная дистанция; необязательна — старый клиент её не шлёт
    distance: Optional[float] = Field(default=0, ge=0, le=MAX_DISTANCE)
    # ID игрока из браузера; необязателен — старый клиент его не шлёт
    player_id: Optional[str] = Field(default=None, max_length=100)


class RenameIn(BaseModel):
    player_id: str = Field(min_length=1, max_length=100)
    new_nick: str = Field(min_length=1, max_length=100)
    # прежний ник: нужен, если записи игрока ещё не привязаны к player_id
    old_nick: Optional[str] = Field(default=None, max_length=100)


class AdminScoreIn(BaseModel):
    score: int = Field(ge=0, le=BIGINT_MAX)
    meters: Optional[float] = Field(default=0, ge=0)


def clean_name(raw: str) -> str:
    name = re.sub(r"[\x00-\x1f\x7f]", "", raw)       # убрать управляющие символы
    name = re.sub(r"\s+", " ", name).strip()[:MAX_NAME_LEN]
    return name or "Игрок"


def clean_pid(raw: Optional[str]) -> Optional[str]:
    pid = (raw or "").strip()
    return pid if re.fullmatch(r"[A-Za-z0-9_-]{8,64}", pid) else None


ADMIN_UKEY = clean_name(ADMIN_NICK).casefold() if ADMIN_NICK and ADMIN_PASS else ""
_ADMIN_KEY = hashlib.sha256(b"pig-admin|" + ADMIN_PASS.encode()).digest()
if not ADMIN_UKEY:
    print("ADMIN_NICK/ADMIN_PASS не заданы — админ-режим выключен")


def _sign(ukey: str, exp: int) -> str:
    return hmac.new(_ADMIN_KEY, f"{ukey}|{exp}".encode(), hashlib.sha256).hexdigest()


def make_token(ukey: str) -> str:
    exp = int(time.time()) + ADMIN_TTL
    return f"{exp}.{_sign(ukey, exp)}"


def valid_token(token: Optional[str], ukey: str) -> bool:
    try:
        exp_s, sig = (token or "").split(".", 1)
        exp = int(exp_s)
    except ValueError:
        return False
    return exp > time.time() and hmac.compare_digest(sig, _sign(ukey, exp))


_auth_hits: dict[str, deque] = defaultdict(deque)


def auth_limited(ip: str) -> bool:
    now = time.monotonic()
    q = _auth_hits[ip]
    while q and now - q[0] > 60:
        q.popleft()
    if len(q) >= AUTH_PER_MINUTE:
        return True
    q.append(now)
    return False


class AdminIn(BaseModel):
    nick: str = Field(max_length=100)
    password: str = Field(max_length=200)


@app.post("/api/admin/auth")
def admin_auth(item: AdminIn, request: Request):
    ip = request.client.host if request.client else "?"
    if auth_limited(ip):
        return JSONResponse({"detail": "Слишком много попыток, подождите минуту"}, status_code=429)
    ok_nick = hmac.compare_digest(clean_name(item.nick).casefold().encode(), ADMIN_UKEY.encode())
    ok_pass = hmac.compare_digest(item.password.encode(), ADMIN_PASS.encode())
    if not (ADMIN_UKEY and ok_nick and ok_pass):
        return JSONResponse({"detail": "Доступ запрещён"}, status_code=403)
    return {"ok": True, "token": make_token(ADMIN_UKEY)}


def lock(cur, *keys: str) -> None:
    """Блокировки на время транзакции (в одном порядке — без взаимных блокировок)."""
    for k in sorted(set(keys)):
        cur.execute("SELECT pg_advisory_xact_lock(hashtext(%s))", (k,))


def best_first(rows: list) -> list:
    return sorted(rows, key=lambda r: (-r["score"], -r["distance"], r["id"]))


def save_player_score(cur, pid: str, name: str, ukey: str, score: int, distance: float, ts: str):
    """Одна строка на player_id: ищет по player_id, обновляет ник и лучший результат.

    Возвращает (id строки, текст ошибки или None).
    """
    lock(cur, "p:" + pid, "u:" + ukey)
    cur.execute("SELECT id, score, distance, ukey FROM scores WHERE player_id = %s", (pid,))
    own = cur.fetchall()
    cur.execute(
        "SELECT 1 FROM scores WHERE ukey = %s AND player_id IS NOT NULL AND player_id <> %s LIMIT 1",
        (ukey, pid),
    )
    if cur.fetchone():
        return None, "Ник занят другим игроком"
    # старые записи с таким ником без player_id переходят к игроку
    cur.execute("SELECT id, score, distance, ukey FROM scores WHERE ukey = %s AND player_id IS NULL", (ukey,))
    legacy = cur.fetchall()
    if own and legacy and not any(r["ukey"] == ukey for r in own):
        return None, "Ник занят другим игроком"
    rows = best_first(own + legacy)
    if not rows:
        cur.execute(
            "INSERT INTO scores (username, score, distance, timestamp, ukey, player_id) "
            "VALUES (%s, %s, %s, %s, %s, %s) RETURNING id",
            (name, score, distance, ts, ukey, pid),
        )
        return cur.fetchone()["id"], None
    keep = rows[0]
    extra = [r["id"] for r in rows[1:]]
    if extra:
        cur.execute("DELETE FROM scores WHERE id = ANY(%s)", (extra,))
    if (score, distance) > (keep["score"], keep["distance"]):
        cur.execute(
            "UPDATE scores SET username = %s, ukey = %s, player_id = %s, score = %s, distance = %s, "
            "timestamp = %s WHERE id = %s",
            (name, ukey, pid, score, distance, ts, keep["id"]),
        )
    else:
        cur.execute(
            "UPDATE scores SET username = %s, ukey = %s, player_id = %s WHERE id = %s",
            (name, ukey, pid, keep["id"]),
        )
    return keep["id"], None


@app.post("/api/scores", status_code=201)
def add_score(item: ScoreIn, request: Request, x_admin_token: Optional[str] = Header(default=None)):
    ip = request.client.host if request.client else "?"
    if rate_limited(ip):
        return JSONResponse({"detail": "Слишком много запросов, подождите минуту"}, status_code=429)
    name = clean_name(item.username)
    ukey = name.casefold()
    is_admin_nick = bool(ADMIN_UKEY) and ukey == ADMIN_UKEY
    if is_admin_nick and not valid_token(x_admin_token, ukey):
        return JSONResponse({"detail": "Этот ник защищён паролем"}, status_code=403)
    pid = None if is_admin_nick else clean_pid(item.player_id)
    distance = float(item.distance or 0)
    ts = datetime.now(timezone.utc).isoformat(timespec="seconds")
    with db() as cur:
        if pid:
            new_id, err = save_player_score(cur, pid, name, ukey, item.score, distance, ts)
            if err:
                return JSONResponse({"detail": err}, status_code=409)
        else:
            cur.execute(
                "INSERT INTO scores (username, score, distance, timestamp, ukey, player_id) "
                "VALUES (%s, %s, %s, %s, %s, %s) RETURNING id",
                (name, item.score, distance, ts, ukey, None),
            )
            new_id = cur.fetchone()["id"]
        rank = None
        if not is_admin_nick:
            cur.execute("SELECT score, distance FROM scores WHERE id = %s", (new_id,))
            best = cur.fetchone()
            cur.execute(RANK_SQL, {"ukey": ukey, "score": best["score"], "distance": best["distance"],
                                   "admin": ADMIN_UKEY})
            rank = cur.fetchone()["rank"]
    return {"id": new_id, "username": name, "score": item.score, "distance": distance,
            "timestamp": ts, "rank": rank, "player_id": pid}


@app.post("/api/player/rename")
def rename_player(item: RenameIn, request: Request):
    ip = request.client.host if request.client else "?"
    if rate_limited(ip):
        return JSONResponse({"detail": "Слишком много запросов, подождите минуту"}, status_code=429)
    pid = clean_pid(item.player_id)
    if not pid:
        raise HTTPException(status_code=422, detail="Некорректный player_id")
    name = clean_name(item.new_nick)
    ukey = name.casefold()
    if ADMIN_UKEY and ukey == ADMIN_UKEY:
        return JSONResponse({"detail": "Этот ник защищён паролем"}, status_code=403)
    old_ukey = clean_name(item.old_nick).casefold() if item.old_nick else None
    if ADMIN_UKEY and old_ukey == ADMIN_UKEY:
        return JSONResponse({"detail": "Доступ запрещён"}, status_code=403)
    with db() as cur:
        lock(cur, "p:" + pid, "u:" + ukey, *(["u:" + old_ukey] if old_ukey else []))
        cur.execute("SELECT id, score, distance, ukey FROM scores WHERE player_id = %s", (pid,))
        own = cur.fetchall()
        if not own and old_ukey:  # записи ещё не привязаны к player_id — берём по прежнему нику
            cur.execute(
                "SELECT id, score, distance, ukey FROM scores WHERE ukey = %s AND player_id IS NULL",
                (old_ukey,),
            )
            own = cur.fetchall()
        if not own:
            return JSONResponse({"detail": "Игрок не найден"}, status_code=404)
        if ADMIN_UKEY and any(r["ukey"] == ADMIN_UKEY for r in own):
            return JSONResponse({"detail": "Доступ запрещён"}, status_code=403)
        # хвосты со старым ником без player_id сливаем в ту же строку, чтобы дубль не остался
        cur.execute(
            "SELECT id, score, distance, ukey FROM scores WHERE ukey = ANY(%s) AND player_id IS NULL",
            (list({r["ukey"] for r in own}),),
        )
        merged = {r["id"]: r for r in own}
        merged.update({r["id"]: r for r in cur.fetchall()})
        rows = best_first(list(merged.values()))
        ids = [r["id"] for r in rows]
        cur.execute("SELECT 1 FROM scores WHERE ukey = %s AND id <> ALL(%s) LIMIT 1", (ukey, ids))
        if cur.fetchone():
            return JSONResponse({"detail": "Ник занят другим игроком"}, status_code=409)
        keep = rows[0]
        if len(ids) > 1:
            cur.execute("DELETE FROM scores WHERE id = ANY(%s)", (ids[1:],))
        cur.execute(
            "UPDATE scores SET username = %s, ukey = %s, player_id = %s WHERE id = %s",
            (name, ukey, pid, keep["id"]),
        )
    return {"ok": True, "player_id": pid, "username": name, "id": keep["id"], "updated": 1}


@app.post("/api/admin/set_score")
def admin_set_score(item: AdminScoreIn, x_admin_token: Optional[str] = Header(default=None)):
    if not ADMIN_UKEY or not valid_token(x_admin_token, ADMIN_UKEY):
        return JSONResponse({"detail": "Доступ запрещён"}, status_code=403)
    distance = float(item.meters or 0)
    if not math.isfinite(distance):
        raise HTTPException(status_code=422, detail="meters должно быть конечным числом")
    name = clean_name(ADMIN_NICK)
    ts = datetime.now(timezone.utc).isoformat(timespec="seconds")
    with db() as cur:
        cur.execute("DELETE FROM scores WHERE ukey = %s", (ADMIN_UKEY,))
        cur.execute(
            "INSERT INTO scores (username, score, distance, timestamp, ukey) "
            "VALUES (%s, %s, %s, %s, %s) RETURNING id",
            (name, item.score, distance, ts, ADMIN_UKEY),
        )
        new_id = cur.fetchone()["id"]
    return {"id": new_id, "username": name, "score": item.score, "distance": distance,
            "meters": distance, "timestamp": ts, "rank": None, "place": None,
            "is_admin": True, "is_pinned": True}


@app.delete("/api/admin/scores/{score_id}")
def admin_delete_score(
    score_id: int,
    all_records: bool = Query(False, alias="all"),
    x_admin_token: Optional[str] = Header(default=None),
):
    """Удаляет запись обычного игрока (только админ).

    all=true — удалить все записи этого игрока (по нику), иначе только запись с этим id.
    Запись админа удалить этим роутом нельзя.
    """
    if not ADMIN_UKEY or not valid_token(x_admin_token, ADMIN_UKEY):
        return JSONResponse({"detail": "Доступ запрещён"}, status_code=403)
    with db() as cur:
        cur.execute("SELECT id, username, ukey FROM scores WHERE id = %s", (score_id,))
        row = cur.fetchone()
        if not row:
            return JSONResponse({"detail": "Запись не найдена"}, status_code=404)
        if row["ukey"] == ADMIN_UKEY or row["username"].casefold() == ADMIN_UKEY:
            return JSONResponse({"detail": "Запись админа удалять нельзя"}, status_code=403)
        if all_records and row["ukey"]:
            cur.execute("DELETE FROM scores WHERE ukey = %s", (row["ukey"],))
        else:
            cur.execute("DELETE FROM scores WHERE id = %s", (score_id,))
        deleted = cur.rowcount
    return {"ok": True, "id": row["id"], "username": row["username"], "deleted": deleted}


@app.get("/api/scores")
def top_scores(
    limit: Optional[int] = Query(None, ge=1, le=1_000_000),
    period: str = Query("all"),
):
    """Почётная запись админа (первой, без места) + обычные игроки с полем place.

    limit не задан — возвращаются ВСЕ обычные игроки; задан — только первые N.
    period=all  — за всё время (по умолчанию);
    period=week — только результаты обычных игроков за последние 7 дней.
    Запись админа возвращается всегда, независимо от period и limit.
    """
    if period not in ("all", "week"):
        raise HTTPException(status_code=422, detail="period должен быть 'all' или 'week'")
    with db() as cur:
        if period == "week":
            since = (datetime.now(timezone.utc) - timedelta(days=7)).isoformat(timespec="seconds")
            cur.execute(TOP_WEEK_SQL, {"since": since, "limit": limit, "admin": ADMIN_UKEY})
        else:
            cur.execute(TOP_SQL, {"limit": limit, "admin": ADMIN_UKEY})
        rows = cur.fetchall()
        adm = None
        if ADMIN_UKEY:
            cur.execute(ADMIN_SQL, (ADMIN_UKEY,))
            adm = cur.fetchone()
    out = []
    if adm:
        a = dict(adm)
        a.update(meters=a["distance"], place=None, is_admin=True, is_pinned=True)
        out.append(a)
    for i, r in enumerate(rows, 1):
        d = dict(r)
        d.update(place=i, is_admin=False, is_pinned=False)
        out.append(d)
    return out


INDEX = Path(__file__).with_name("index.html")   # index.html лежит рядом с main.py


@app.get("/api/health")
@app.head("/api/health")
def health():
    return {"status": "ok"}


@app.get("/", include_in_schema=False)
def game():
    """По адресу сервера (http://IP:8000) открывается сама игра."""
    if INDEX.is_file():
        return FileResponse(INDEX, media_type="text/html")
    return JSONResponse({"detail": "Положите index.html рядом с main.py"}, status_code=404)


if __name__ == "__main__":
    # Запуск кнопкой Run в PyCharm: python main.py
    import socket

    import uvicorn

    port = int(os.getenv("PORT", "8000"))
    try:  # узнаём адрес компьютера в локальной сети
        sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        sock.connect(("8.8.8.8", 80))
        ip = sock.getsockname()[0]
        sock.close()
    except OSError:
        ip = "127.0.0.1"
    print(f"\nИгра: http://{ip}:{port}   (на этом компьютере: http://127.0.0.1:{port})\n")
    uvicorn.run("main:app", host="0.0.0.0", port=port, reload=False)
