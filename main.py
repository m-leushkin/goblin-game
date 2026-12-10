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

Таблица лидеров: лучший результат каждого игрока (имя без учёта регистра),
сортировка по очкам (убывание), при равных очках — по дистанции (убывание),
при равных и очках, и дистанции — кто раньше (меньший id).

GET /api/scores?period=all|week — за всё время (по умолчанию) или за последние 7 дней.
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
                   ukey      TEXT
               )"""
        )
        # миграция для уже существующей таблицы
        cur.execute("ALTER TABLE scores ADD COLUMN IF NOT EXISTS ukey TEXT")
        cur.execute("ALTER TABLE scores ADD COLUMN IF NOT EXISTS distance DOUBLE PRECISION NOT NULL DEFAULT 0")
        cur.execute("ALTER TABLE scores ALTER COLUMN score TYPE BIGINT")
        # ключ имени без учёта регистра (casefold корректно работает с кириллицей)
        cur.execute("SELECT id, username FROM scores WHERE ukey IS NULL")
        for row in cur.fetchall():
            cur.execute("UPDATE scores SET ukey = %s WHERE id = %s", (row["username"].casefold(), row["id"]))
        cur.execute("CREATE INDEX IF NOT EXISTS idx_scores_rank ON scores (score DESC, distance DESC, id ASC)")
        cur.execute("CREATE INDEX IF NOT EXISTS idx_scores_ukey ON scores (ukey)")


init_db()

# Лучший результат каждого игрока (имена без учёта регистра), топ-N:
# очки ↓, при равенстве — дистанция ↓, затем кто раньше (id ↑)
TOP_SQL = """
SELECT id, username, score, distance, timestamp FROM (
    SELECT *, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
) t
WHERE rn = 1
ORDER BY score DESC, distance DESC, id ASC
LIMIT %s
"""

# То же самое, но учитываются только результаты не раньше заданного момента (%(since)s).
# Фильтр стоит внутри подзапроса, поэтому для каждого игрока выбирается
# лучший результат именно за этот период.
# timestamp хранится как ISO-строка UTC одного и того же формата
# (2026-01-31T12:00:00+00:00), поэтому строки сравниваются корректно.
TOP_WEEK_SQL = """
SELECT id, username, score, distance, timestamp FROM (
    SELECT *, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
    WHERE timestamp >= %(since)s
) t
WHERE rn = 1
ORDER BY score DESC, distance DESC, id ASC
LIMIT %(limit)s
"""

# Место результата среди лучших результатов остальных игроков
RANK_SQL = """
SELECT COUNT(*) + 1 AS rank FROM (
    SELECT score, distance, ROW_NUMBER() OVER (
        PARTITION BY ukey ORDER BY score DESC, distance DESC, id ASC
    ) AS rn
    FROM scores
    WHERE ukey <> %(ukey)s
) t
WHERE rn = 1
  AND (score > %(score)s OR (score = %(score)s AND distance > %(distance)s))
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


class AdminScoreIn(BaseModel):
    score: int = Field(ge=0, le=BIGINT_MAX)
    meters: Optional[float] = Field(default=0, ge=0)


def clean_name(raw: str) -> str:
    name = re.sub(r"[\x00-\x1f\x7f]", "", raw)       # убрать управляющие символы
    name = re.sub(r"\s+", " ", name).strip()[:MAX_NAME_LEN]
    return name or "Игрок"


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


@app.post("/api/scores", status_code=201)
def add_score(item: ScoreIn, request: Request, x_admin_token: Optional[str] = Header(default=None)):
    ip = request.client.host if request.client else "?"
    if rate_limited(ip):
        return JSONResponse({"detail": "Слишком много запросов, подождите минуту"}, status_code=429)
    name = clean_name(item.username)
    ukey = name.casefold()
    if ADMIN_UKEY and ukey == ADMIN_UKEY and not valid_token(x_admin_token, ukey):
        return JSONResponse({"detail": "Этот ник защищён паролем"}, status_code=403)
    distance = float(item.distance or 0)
    ts = datetime.now(timezone.utc).isoformat(timespec="seconds")
    with db() as cur:
        cur.execute(
            "INSERT INTO scores (username, score, distance, timestamp, ukey) "
            "VALUES (%s, %s, %s, %s, %s) RETURNING id",
            (name, item.score, distance, ts, ukey),
        )
        new_id = cur.fetchone()["id"]
        cur.execute(RANK_SQL, {"ukey": ukey, "score": item.score, "distance": distance})
        rank = cur.fetchone()["rank"]
    return {"id": new_id, "username": name, "score": item.score, "distance": distance,
            "timestamp": ts, "rank": rank}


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
        cur.execute(RANK_SQL, {"ukey": ADMIN_UKEY, "score": item.score, "distance": distance})
        rank = cur.fetchone()["rank"]
    return {"id": new_id, "username": name, "score": item.score, "distance": distance,
            "timestamp": ts, "rank": rank, "is_admin": True}


@app.get("/api/scores")
def top_scores(
    limit: int = Query(5, ge=1, le=50),
    period: str = Query("all"),
):
    """Топ игроков (лучший результат каждого): очки ↓, затем дистанция ↓.

    period=all  — за всё время (по умолчанию);
    period=week — только результаты за последние 7 дней.
    """
    if period not in ("all", "week"):
        raise HTTPException(status_code=422, detail="period должен быть 'all' или 'week'")
    with db() as cur:
        if period == "week":
            since = (datetime.now(timezone.utc) - timedelta(days=7)).isoformat(timespec="seconds")
            cur.execute(TOP_WEEK_SQL, {"since": since, "limit": limit})
        else:
            cur.execute(TOP_SQL, (limit,))
        rows = cur.fetchall()
    out = []
    for r in rows:
        d = dict(r)
        d["is_admin"] = bool(ADMIN_UKEY) and d["username"].casefold() == ADMIN_UKEY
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
