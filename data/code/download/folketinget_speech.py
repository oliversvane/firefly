#!/usr/bin/env -S uv run --script
# /// script
# requires-python = ">=3.10"
# dependencies = ["browser-cookie3>=0.19.1"]
# ///
"""ft.dk parliament archiver: transcripts + audio -> SQLite, with delta sync.

Discovers every meeting URL via ft.dk's advanced-search listing (one request,
un-paginated, all groups at once; currently 54+). Diffs against the DB,
fetches missing ones, extracts the embedded transcript (speakers + per-speech
timestamps), and downloads the audio-only MP3 flavor from Kaltura in parallel.

Cookie handling: reads cf_clearance from your running browser (Chrome by
default). If stale, launches the same browser at ft.dk so CF can re-solve
silently, then re-reads the cookie. No manual copy-paste.

Usage:
  ./ftdk_transcribe.py                      # delta sync (full history)
  ./ftdk_transcribe.py --from 01-01-2024    # narrow to recent period
  ./ftdk_transcribe.py --groups salen mof   # filter discovered set
  ./ftdk_transcribe.py --url <ft.dk URL>    # one meeting only
  ./ftdk_transcribe.py --stats
"""

from __future__ import annotations

import argparse, html, itertools, json, os, platform, re, shutil, sqlite3
import subprocess, sys, threading, time
import urllib.error, urllib.parse, urllib.request
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta, timezone
from pathlib import Path

# --- constants ---------------------------------------------------------------

ROOT = Path(__file__).resolve().parent
DB_PATH = ROOT / "ftdk.sqlite"
AUDIO_DIR = ROOT / "audio"
ENV_PATH = ROOT / ".env"

KALTURA_PARTNER = 2158211
KALTURA_API = "https://cdnapisec.kaltura.com/api_v3/service/multirequest"

# ft.dk's advanced-search page (?as=1) returns every meeting URL in the date
# range -- all groups, all sessions, un-paginated. ~6500 URLs for 2010-today.
LISTING_URL = ("https://www.ft.dk/aktuelt/webtv/video/20251/salen/33.aspx"
               "?as=1&committee=&selectedMeetingType="
               "&from={from_date}&to={to_date}")
REFRESH_URL = "https://www.ft.dk/aktuelt/webtv/video/20251/salen/33.aspx"
DISCOVERY_FROM = "01-01-2010"

REQUEST_DELAY = 0.1        # per-worker sleep before each page fetch -- be polite
SCAN_CONCURRENCY = 4       # parallel ft.dk page fetches (Phase 1)
AUDIO_CONCURRENCY = 4      # parallel audio downloads (Phase 2)
RETRY_MIN_AGE_DAYS = 7     # don't re-check a pending meeting sooner than this

# Headers matching the Chrome fingerprint cf_clearance is bound to.
UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
      "(KHTML, like Gecko) Chrome/144.0.0.0 Safari/537.36")
BROWSER_HEADERS = {
    "user-agent": UA,
    "accept": ("text/html,application/xhtml+xml,application/xml;q=0.9,"
               "image/avif,image/webp,image/apng,*/*;q=0.8"),
    "accept-language": "en-US,en;q=0.9",
    "sec-ch-ua": '"Not(A:Brand";v="8", "Chromium";v="144", "Google Chrome";v="144"',
    "sec-ch-ua-mobile": "?0", "sec-ch-ua-platform": '"Linux"',
    "sec-fetch-dest": "document", "sec-fetch-mode": "navigate",
    "sec-fetch-site": "none", "sec-fetch-user": "?1",
    "upgrade-insecure-requests": "1",
}

BROWSER_ORDER = ("chrome", "chromium", "brave", "edge", "firefox")
BROWSER_CMDS = {
    "chrome":   ["google-chrome", "google-chrome-stable", "/opt/google/chrome/chrome"],
    "chromium": ["chromium", "chromium-browser"],
    "brave":    ["brave", "brave-browser"],
    "edge":     ["microsoft-edge", "microsoft-edge-stable"],
    "firefox":  ["firefox"],
}

# --- regexes -----------------------------------------------------------------

FT_PATH_RE     = re.compile(r"/aktuelt/webtv/video/(\d+)/([^/]+)/([^/]+)\.aspx", re.I)
MEETING_URL_RE = re.compile(r"/aktuelt/webtv/video/(\d+)/([a-zæøå]+)/([^\"'?#\s<>]+)\.aspx", re.I)
CF_RE          = re.compile(r"cf_clearance=([^;]+)")
TAG_RE         = re.compile(r"<[^>]+>")
WS_RE          = re.compile(r"[ \t ]+")
TID_RE         = re.compile(r'<div class="video-item-content" id="tid_(\d+)">(.*?)</div></div>', re.DOTALL)
SPEAKER_RE     = re.compile(r'<a href="#pv" onclick="playSpeach\((\d+)\)">([^<]*)</a>')
AGENDA_RE = re.compile(
    r'new\s+AgendaItem\(\s*"([^"]*)"\s*,\s*"((?:[^"\\]|\\.)*)"\s*,'
    r'\s*"([^"]*)"\s*,\s*"([^"]*)"\s*\)')
SPEACH_RE = re.compile(
    r'new\s+SpeachItem\(\s*"([^"]*)"\s*,\s*(\d+)\s*,'
    r'\s*"([^"]*)"\s*,\s*"([^"]*)"\s*,'
    r'\s*"((?:[^"\\]|\\.)*)"\s*,\s*"((?:[^"\\]|\\.)*)"\s*,'
    r'\s*"([^"]*)"\s*\)')
META_REGEXES = {
    "title":         re.compile(r'curMeetingTitle\s*=\s*"([^"]+)"'),
    "date":          re.compile(r'curMeetingDate\s*=\s*"Dato:\s*([^"]+)"'),
    "start_time":    re.compile(r'curStartTime\s*=\s*"([^"]+)"'),
    "end_time":      re.compile(r'curEndTime\s*=\s*"([^"]+)"'),
    "session":       re.compile(r'curSession\s*=\s*"([^"]+)"'),
    "group":         re.compile(r'curParliamentaryGroup\s*=\s*"([^"]+)"'),
    "reference_id":  re.compile(r'curVID\s*=\s*"(\d+)"'),
}

# --- .env + cookie resolution ------------------------------------------------

def load_env(path: Path = ENV_PATH) -> None:
    if not path.exists():
        return
    for ln in path.read_text().splitlines():
        ln = ln.strip()
        if not ln or ln.startswith("#") or "=" not in ln:
            continue
        k, _, v = ln.partition("=")
        v = v.strip()
        if v and v[0] == v[-1] and v[0] in ("'", '"'):
            v = v[1:-1]
        os.environ.setdefault(k.strip(), v)


def cf_value(hdr: str | None) -> str | None:
    m = CF_RE.search(hdr or "")
    return m.group(1) if m else None


def cookie_from_browser(preferred: str | None = None) -> tuple[str, str | None]:
    """Read ft.dk cookies from a browser cookie store. Returns (header, name)
    or ("", None) if no browser had a cf_clearance for ft.dk."""
    try:
        import browser_cookie3  # type: ignore
    except ImportError:
        return "", None
    for name in ([preferred] if preferred else BROWSER_ORDER):
        if not name:
            continue
        fn = getattr(browser_cookie3, name, None)
        if not fn:
            continue
        try:
            jar = fn(domain_name="ft.dk")
        except Exception:
            continue
        hdr = "; ".join(f"{c.name}={c.value}" for c in jar
                        if c.domain and "ft.dk" in c.domain)
        if "cf_clearance=" in hdr:
            return hdr, name
    return "", None


def open_in_browser(browser: str | None, url: str) -> bool:
    """Launch `browser` (or OS default) with `url`. Returns True if launched."""
    candidates = list(BROWSER_CMDS.get(browser or "", []))
    system = platform.system()
    if system == "Linux":
        candidates.append("xdg-open")
    elif system == "Darwin":
        candidates.append("open")
    elif system == "Windows":
        try:
            os.startfile(url)  # type: ignore[attr-defined]
            return True
        except Exception:
            return False
    for cmd in candidates:
        try:
            subprocess.Popen([cmd, url],
                             stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
            return True
        except (FileNotFoundError, OSError):
            continue
    return False


def refresh_cookie(preferred: str | None, current: str,
                   timeout: int = 60) -> tuple[str, str | None]:
    """Open ft.dk in the user's browser so CF can silently re-solve, then
    poll for a new cf_clearance. Returns (new_cookie, browser_name) or
    (current, None) on failure."""
    old = cf_value(current)
    for name in ([preferred] if preferred else BROWSER_ORDER):
        if not (name and open_in_browser(name, REFRESH_URL)):
            continue
        print(f"  opened ft.dk in {name} -- waiting up to {timeout}s for "
              "cf_clearance to update...", file=sys.stderr)
        deadline = time.monotonic() + timeout
        while time.monotonic() < deadline:
            time.sleep(1)
            new, browser = cookie_from_browser(name)
            if cf_value(new) and cf_value(new) != old:
                print(f"  cookie refreshed ({browser})", file=sys.stderr)
                return new, browser
        print(f"  (timed out -- if the {name} tab shows a 'verify you are "
              "human' checkbox, click it and re-run)", file=sys.stderr)
        return current, None
    print("  (no browser launcher found)", file=sys.stderr)
    return current, None


class CookieHolder:
    """Mutable cookie string with optional single-flight auto-refresh.

    Concurrent callers stuck on a stale cookie all end up here; only the
    first actually opens the browser. The others notice the value has
    already moved on and just return True so they can retry with it.
    """
    def __init__(self, value: str, browser: str | None, auto: bool):
        self.value, self.browser, self.auto = value, browser, auto
        self._lock = threading.Lock()

    def try_refresh(self, stale_value: str) -> bool:
        if not self.auto:
            return False
        with self._lock:
            if self.value != stale_value:
                return True  # another thread already refreshed
            new, browser = refresh_cookie(self.browser, self.value)
            if new and cf_value(new) != cf_value(self.value):
                self.value, self.browser = new, browser
                return True
        return False


# --- HTTP --------------------------------------------------------------------

class _NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *a, **k): return None


_OPENER = urllib.request.build_opener(_NoRedirect)


def is_cf_challenge(body: bytes) -> bool:
    return b"Just a moment" in body[:2000] or b"cf-chl-opt" in body[:4000]


class CookieExpired(Exception):
    pass


COOKIE_EXPIRED_MSG = (
    "Cloudflare challenge hit -- cookie went stale. Reload ft.dk in the "
    "browser the script reads from (Chrome by default), then re-run.")


def http_get(url: str, cookies: CookieHolder | str = "",
             timeout: int = 60) -> tuple[int, bytes]:
    """GET that doesn't follow redirects. On a CF challenge, auto-refreshes
    the cookie via the user's browser (once) and retries."""
    # Percent-encode any non-ASCII in the URL (groups like "ælu") while
    # preserving URL structure characters and already-encoded sequences.
    safe_url = urllib.parse.quote(url, safe=":/?&=%.-_~+#")

    def _do(cookie: str) -> tuple[int, bytes]:
        hdrs = {**BROWSER_HEADERS}
        if cookie:
            hdrs["cookie"] = cookie
        req = urllib.request.Request(safe_url, headers=hdrs)
        try:
            with _OPENER.open(req, timeout=timeout) as r:
                return r.status, r.read()
        except urllib.error.HTTPError as e:
            try:
                return e.code, e.read()
            except Exception:
                return e.code, b""

    if isinstance(cookies, CookieHolder):
        stale = cookies.value
        status, body = _do(stale)
        if status == 403 and is_cf_challenge(body) and cookies.try_refresh(stale):
            status, body = _do(cookies.value)
        return status, body
    return _do(cookies or "")


# --- transcript extraction ---------------------------------------------------

def parse_ts(s: str | None) -> datetime | None:
    if not s:
        return None
    s = s.strip().replace("/", "-").replace("T", " ")
    if not s:
        return None
    for fmt in ("%Y-%m-%d %H:%M:%S.%f", "%Y-%m-%d %H:%M:%S"):
        try:
            return datetime.strptime(s, fmt)
        except ValueError:
            continue
    raise ValueError(f"Unrecognized timestamp: {s!r}")


def _relsecs(dt: datetime | None, ref: datetime | None) -> float | None:
    return round((dt - ref).total_seconds(), 2) if dt and ref else None


def strip_tags(frag: str) -> str:
    frag = re.sub(r"<br\s*/?>", "\n", frag, flags=re.I)
    frag = re.sub(r"</p\s*>", "\n", frag, flags=re.I)
    frag = html.unescape(TAG_RE.sub("", frag))
    return "\n".join(ln for ln in (WS_RE.sub(" ", ln).strip()
                                    for ln in frag.splitlines()) if ln)


def extract_transcript(doc: str) -> tuple[dict, list[dict], list[dict]]:
    meta: dict = {k: (m.group(1) if (m := rx.search(doc)) else None)
                  for k, rx in META_REGEXES.items()}
    start = parse_ts(meta["start_time"])
    if start is None:
        return meta, [], []

    def _ts_pair(s: str, e: str) -> tuple[str | None, str | None, float | None, float | None]:
        ds, de = parse_ts(s), parse_ts(e)
        return (ds.isoformat() if ds else None,
                de.isoformat() if de else None,
                _relsecs(ds, start), _relsecs(de, start))

    agenda = []
    for item, title, s, e in AGENDA_RE.findall(doc):
        st, et, ss, es = _ts_pair(s, e)
        agenda.append({"item": item, "title": html.unescape(title).strip(),
                       "start_time": st, "end_time": et,
                       "start_seconds": ss, "end_seconds": es})

    texts = {tid: strip_tags(inner) for tid, inner in TID_RE.findall(doc)}
    speakers = {int(idx): html.unescape(nm).strip()
                for idx, nm in SPEAKER_RE.findall(doc)}

    speeches = []
    for i, (item, grp, s, e, spk, spk_t, sid) in enumerate(SPEACH_RE.findall(doc)):
        st, et, ss, es = _ts_pair(s, e)
        speeches.append({
            "index": i, "agenda_item": item, "group_number": int(grp),
            "speaker": speakers.get(i) or html.unescape(spk).strip() or None,
            "speaker_title": html.unescape(spk_t).strip() or None,
            "speach_id": sid, "start_time": st, "end_time": et,
            "start_seconds": ss, "end_seconds": es,
            "text": texts.get(sid, ""),
        })
    return meta, agenda, speeches


# --- Kaltura audio -----------------------------------------------------------

def kaltura_lookup(ref_id: str) -> tuple[dict, list[dict]]:
    payload = json.dumps({
        "1": {"service": "session", "action": "startWidgetSession",
              "widgetId": f"_{KALTURA_PARTNER}"},
        "2": {"service": "baseentry", "action": "listByReferenceId",
              "ks": "{1:result:ks}", "refId": ref_id},
        "3": {"service": "flavorasset", "action": "getByEntryId",
              "ks": "{1:result:ks}", "entryId": "{2:result:objects:0:id}"},
        "format": 1,
    }).encode()
    req = urllib.request.Request(KALTURA_API, data=payload,
                                 headers={"content-type": "application/json"})
    with urllib.request.urlopen(req, timeout=30) as r:
        data = json.load(r)
    entries = (data[1] or {}).get("objects") or []
    return (entries[0], data[2] or []) if entries else ({}, [])


def pick_audio_flavor(flavors: list[dict]) -> dict | None:
    return next((f for f in flavors
                 if f.get("fileExt") == "mp3" and f.get("status") == 2), None)


def flavor_url(entry: str, flavor: str) -> str:
    return (f"https://cdnapisec.kaltura.com/p/{KALTURA_PARTNER}/sp/0/playManifest/"
            f"entryId/{entry}/format/download/protocol/https/flavorId/{flavor}")


def download_file(url: str, dest: Path) -> int:
    tmp = dest.with_suffix(dest.suffix + ".part")
    req = urllib.request.Request(url, headers={"user-agent": UA})
    with urllib.request.urlopen(req, timeout=180) as r, open(tmp, "wb") as f:
        shutil.copyfileobj(r, f, length=1 << 17)
    tmp.rename(dest)
    return dest.stat().st_size


# --- SQLite ------------------------------------------------------------------

SCHEMA = """
CREATE TABLE IF NOT EXISTS meetings (
  id TEXT PRIMARY KEY, session TEXT NOT NULL, grp TEXT NOT NULL,
  meeting_slug TEXT NOT NULL, source_url TEXT NOT NULL,
  reference_id TEXT, kaltura_entry_id TEXT, title TEXT, date TEXT,
  start_time TEXT, end_time TEXT, duration_seconds INTEGER,
  speech_count INTEGER DEFAULT 0, agenda_count INTEGER DEFAULT 0,
  audio_path TEXT, audio_size_bytes INTEGER, has_transcript INTEGER DEFAULT 0,
  first_seen_at TEXT NOT NULL, last_updated_at TEXT NOT NULL,
  UNIQUE(session, grp, meeting_slug)
);
CREATE TABLE IF NOT EXISTS agenda_items (
  meeting_id TEXT NOT NULL REFERENCES meetings(id) ON DELETE CASCADE,
  ord INTEGER NOT NULL, item TEXT NOT NULL, title TEXT,
  start_time TEXT, end_time TEXT, start_seconds REAL, end_seconds REAL,
  PRIMARY KEY (meeting_id, ord)
);
CREATE TABLE IF NOT EXISTS speeches (
  meeting_id TEXT NOT NULL REFERENCES meetings(id) ON DELETE CASCADE,
  speech_index INTEGER NOT NULL, agenda_item TEXT, group_number INTEGER,
  speaker TEXT, speaker_title TEXT, speach_id TEXT,
  start_time TEXT, end_time TEXT, start_seconds REAL, end_seconds REAL, text TEXT,
  PRIMARY KEY (meeting_id, speech_index)
);
CREATE INDEX IF NOT EXISTS idx_agenda_item ON agenda_items(meeting_id, item);
CREATE INDEX IF NOT EXISTS idx_speeches_speaker ON speeches(speaker);
CREATE INDEX IF NOT EXISTS idx_speeches_meeting_agenda ON speeches(meeting_id, agenda_item);
CREATE INDEX IF NOT EXISTS idx_meetings_date ON meetings(date);
CREATE INDEX IF NOT EXISTS idx_meetings_audio_pending ON meetings(reference_id, audio_path);
"""

MEETING_COLS = ("id session grp meeting_slug source_url reference_id kaltura_entry_id "
                "title date start_time end_time duration_seconds speech_count "
                "agenda_count audio_path audio_size_bytes has_transcript "
                "first_seen_at last_updated_at").split()
# On re-upsert, preserve these if the new row doesn't have them.
_PRESERVE = ("reference_id kaltura_entry_id title date start_time end_time "
             "duration_seconds audio_path audio_size_bytes").split()


def open_db(path: Path) -> sqlite3.Connection:
    conn = sqlite3.connect(path, check_same_thread=False)
    conn.executescript(
        "PRAGMA foreign_keys = ON; "
        "PRAGMA journal_mode = WAL; "
        "PRAGMA synchronous = NORMAL;")
    conn.executescript(SCHEMA)
    conn.row_factory = sqlite3.Row
    return conn


def now_iso() -> str:
    return datetime.now(timezone.utc).isoformat(timespec="seconds")


def meeting_id(session: str, group: str, slug: str) -> str:
    return f"{session}-{group}-{slug}"


def db_upsert_meeting(conn: sqlite3.Connection, lock: threading.Lock, row: dict,
                      agenda: list[dict], speeches: list[dict]) -> None:
    now = now_iso()
    row = {**row, "first_seen_at": now, "last_updated_at": now}
    set_clauses = [f"{c} = COALESCE(excluded.{c}, meetings.{c})"
                   if c in _PRESERVE
                   else f"{c} = excluded.{c}"
                   for c in MEETING_COLS
                   if c not in ("id", "session", "grp", "meeting_slug", "first_seen_at")]
    sql = (f"INSERT INTO meetings ({', '.join(MEETING_COLS)}) "
           f"VALUES ({', '.join(':' + c for c in MEETING_COLS)}) "
           f"ON CONFLICT(id) DO UPDATE SET {', '.join(set_clauses)}")

    mid = row["id"]
    with lock, conn:
        conn.execute(sql, row)
        conn.execute("DELETE FROM agenda_items WHERE meeting_id=?", (mid,))
        if agenda:
            conn.executemany(
                "INSERT INTO agenda_items (meeting_id, ord, item, title, "
                "start_time, end_time, start_seconds, end_seconds) "
                "VALUES (?,?,?,?,?,?,?,?)",
                [(mid, i, a["item"], a["title"], a["start_time"], a["end_time"],
                  a["start_seconds"], a["end_seconds"])
                 for i, a in enumerate(agenda)])
        conn.execute("DELETE FROM speeches WHERE meeting_id=?", (mid,))
        if speeches:
            conn.executemany(
                "INSERT INTO speeches (meeting_id, speech_index, agenda_item, "
                "group_number, speaker, speaker_title, speach_id, start_time, "
                "end_time, start_seconds, end_seconds, text) "
                "VALUES (?,?,?,?,?,?,?,?,?,?,?,?)",
                [(mid, s["index"], s["agenda_item"], s["group_number"],
                  s["speaker"], s["speaker_title"], s["speach_id"],
                  s["start_time"], s["end_time"],
                  s["start_seconds"], s["end_seconds"], s["text"])
                 for s in speeches])


# --- scanning + discovery ----------------------------------------------------

def meeting_url(session: str, group: str, slug: str) -> str:
    return f"https://www.ft.dk/aktuelt/webtv/video/{session}/{group}/{slug}.aspx"


def scan_one(conn: sqlite3.Connection, lock: threading.Lock,
             session: str, group: str, slug: str,
             cookies: CookieHolder | str) -> str:
    group = group.lower()
    url = meeting_url(session, group, slug)
    status, body = http_get(url, cookies=cookies)
    if status == 403 and is_cf_challenge(body):
        raise CookieExpired(COOKIE_EXPIRED_MSG)
    if status in (301, 302, 404):
        return "missing"
    if status != 200:
        return f"http-{status}"

    meta, agenda, speeches = extract_transcript(body.decode("utf-8", "replace"))
    dur = None
    try:
        st, et = parse_ts(meta.get("start_time")), parse_ts(meta.get("end_time"))
        if st and et:
            dur = int((et - st).total_seconds())
    except ValueError:
        pass

    row: dict[str, object | None] = {c: None for c in MEETING_COLS}
    row.update(
        id=meeting_id(session, group, slug),
        session=meta.get("session") or session,
        grp=meta.get("group") or group,
        meeting_slug=slug, source_url=url,
        reference_id=meta.get("reference_id"),
        title=meta.get("title"), date=meta.get("date"),
        start_time=meta.get("start_time"), end_time=meta.get("end_time"),
        duration_seconds=dur,
        speech_count=len(speeches), agenda_count=len(agenda),
        has_transcript=1 if speeches else 0,
    )
    db_upsert_meeting(conn, lock, row, agenda, speeches)
    return "stored" if speeches else "no-transcript"


def discover_meetings(cookies: CookieHolder, from_date: str,
                      to_date: str) -> list[tuple[str, str, str]]:
    """Scrape ft.dk's advanced-search listing. Returns (session, group, slug)
    tuples. One HTTP request; ft.dk returns all matches un-paginated."""
    status, body = http_get(LISTING_URL.format(from_date=from_date, to_date=to_date),
                            cookies=cookies)
    if status == 403 and is_cf_challenge(body):
        raise CookieExpired(COOKIE_EXPIRED_MSG)
    if status != 200:
        raise RuntimeError(f"listing HTTP {status}")
    seen: dict[tuple[str, str, str], None] = {}
    for m in MEETING_URL_RE.finditer(body.decode("utf-8", "replace")):
        session, group, slug = m.group(1), m.group(2).lower(), m.group(3)
        if slug and not slug.endswith("."):   # skip "/salen/.aspx" garbage
            seen[(session, group, slug)] = None
    return list(seen.keys())


def plan_scan_work(
    conn: sqlite3.Connection, discovered: list[tuple[str, str, str]],
) -> tuple[list[tuple[str, str, str]], list[tuple[str, str, str]], int]:
    """Split discovered meetings into (new, retry, skipped_fresh).

    - new: not in DB yet.
    - retry: in DB with has_transcript=0 AND last_updated_at older than
      RETRY_MIN_AGE_DAYS -- transcript may have landed since we last looked.
    - skipped_fresh: in DB without transcript but last re-checked recently;
      almost always committee meetings that will never get one. Reported as
      a count so you know why retry_l is shorter than on a first run.
    """
    cutoff = (datetime.now(timezone.utc) - timedelta(days=RETRY_MIN_AGE_DAYS)
              ).isoformat(timespec="seconds")
    existing = {
        r["id"]: (bool(r["has_transcript"]), r["last_updated_at"])
        for r in conn.execute(
            "SELECT id, has_transcript, last_updated_at FROM meetings")
    }
    new_l: list[tuple[str, str, str]] = []
    retry_l: list[tuple[str, str, str]] = []
    skipped_fresh = 0
    for d in discovered:
        mid = meeting_id(*d)
        if mid not in existing:
            new_l.append(d)
            continue
        has_tx, last_updated = existing[mid]
        if has_tx:
            continue
        if last_updated < cutoff:
            retry_l.append(d)
        else:
            skipped_fresh += 1
    return new_l, retry_l, skipped_fresh


def scan_meetings(conn: sqlite3.Connection, lock: threading.Lock,
                  items: list[tuple[str, str, str]],
                  cookies: CookieHolder, counts: dict[str, int],
                  concurrency: int, label: str = "") -> None:
    total = len(items)
    counts_lock = threading.Lock()
    progress = itertools.count(1)  # thread-safe

    def worker(session: str, group: str, slug: str) -> tuple[str, str, str, str]:
        time.sleep(REQUEST_DELAY)
        try:
            tag = scan_one(conn, lock, session, group, slug, cookies)
        except CookieExpired:
            raise
        except Exception as e:
            tag = f"error {type(e).__name__}: {e}"
        return session, group, slug, tag

    with ThreadPoolExecutor(max_workers=concurrency) as pool:
        futures = [pool.submit(worker, s, g, sl) for s, g, sl in items]
        try:
            for fut in as_completed(futures):
                session, group, slug, tag = fut.result()  # CookieExpired propagates
                with counts_lock:
                    key = "error" if tag.startswith("error") else tag
                    counts[key] = counts.get(key, 0) + 1
                print(f"  [{next(progress)}/{total}] {label}"
                      f"{session}/{group}/{slug}: {tag}", file=sys.stderr)
        except CookieExpired:
            for f in futures:
                f.cancel()
            raise


# --- parallel audio ----------------------------------------------------------

def download_one_audio(conn: sqlite3.Connection, lock: threading.Lock,
                       mid: str, ref_id: str) -> tuple[str, str, int]:
    """Download the MP3 for one meeting, update its DB row. Returns
    (mid, status_tag, mb_written)."""
    dest = AUDIO_DIR / f"{mid}.mp3"
    try:
        entry, flavors = kaltura_lookup(ref_id)
    except Exception as e:
        return mid, f"kaltura-error: {type(e).__name__}", 0

    flavor = pick_audio_flavor(flavors)
    entry_id = entry.get("id") if entry else None
    if not entry or not flavor:
        if entry_id:
            with lock, conn:
                conn.execute(
                    "UPDATE meetings SET kaltura_entry_id=?, last_updated_at=? "
                    "WHERE id=?", (entry_id, now_iso(), mid))
        return mid, "no-mp3-yet", 0

    size_hint = int(flavor.get("sizeInBytes") or 0)
    if dest.exists() and size_hint and dest.stat().st_size == size_hint:
        written = dest.stat().st_size
    else:
        try:
            written = download_file(flavor_url(entry["id"], flavor["id"]), dest)
        except Exception as e:
            return mid, f"download-error: {type(e).__name__}", 0

    with lock, conn:
        conn.execute(
            "UPDATE meetings SET audio_path=?, audio_size_bytes=?, "
            "kaltura_entry_id=?, last_updated_at=? WHERE id=?",
            (str(dest.relative_to(ROOT)), written, entry["id"], now_iso(), mid))
    return mid, "ok", int(written / 1e6)


def download_audio_phase(conn: sqlite3.Connection, lock: threading.Lock,
                         concurrency: int) -> None:
    pending = conn.execute(
        "SELECT id, reference_id FROM meetings "
        "WHERE audio_path IS NULL AND reference_id IS NOT NULL "
        "AND reference_id <> '' ORDER BY id"
    ).fetchall()
    if not pending:
        print("[audio] nothing pending", file=sys.stderr)
        return

    AUDIO_DIR.mkdir(parents=True, exist_ok=True)
    total = len(pending)
    print(f"[audio] {total} meetings pending, {concurrency} workers",
          file=sys.stderr)
    counts: dict[str, int] = {}
    mb_total = 0
    start = time.monotonic()
    with ThreadPoolExecutor(max_workers=concurrency) as pool:
        futures = [pool.submit(download_one_audio, conn, lock,
                               r["id"], r["reference_id"]) for r in pending]
        for i, fut in enumerate(as_completed(futures), 1):
            try:
                mid, tag, mb = fut.result()
            except Exception as e:
                mid, tag, mb = "?", f"worker-crash: {e}", 0
            counts[tag] = counts.get(tag, 0) + 1
            mb_total += mb
            msg = f"  [{i}/{total}] {mid}: {tag}"
            if mb:
                msg += f" ({mb} MB)"
            print(msg, file=sys.stderr)

    elapsed = time.monotonic() - start
    print(f"[audio] done in {elapsed:.0f}s ({mb_total/1024:.1f} GB); {dict(counts)}",
          file=sys.stderr)


# --- commands ----------------------------------------------------------------

def cmd_stats(conn: sqlite3.Connection) -> None:
    rows = conn.execute("""
        SELECT session, grp, COUNT(*) AS meetings,
               SUM(has_transcript) AS with_transcript,
               SUM(audio_path IS NOT NULL) AS with_audio,
               COALESCE(SUM(audio_size_bytes), 0) AS audio_bytes,
               MIN(date) AS first_date, MAX(date) AS last_date
        FROM meetings GROUP BY session, grp ORDER BY session DESC, grp
    """).fetchall()
    print("== ftdk.sqlite ==")
    if not rows:
        print("(empty)")
        return
    for r in rows:
        print(f"  {r['session']}/{r['grp']}: {r['meetings']} meetings "
              f"({r['first_date']} - {r['last_date']})  "
              f"{r['with_transcript']} transcripts  "
              f"{r['with_audio']} audio ({r['audio_bytes']/1e9:.2f} GB)")
    t = conn.execute(
        "SELECT COUNT(*) c, SUM(speech_count) s, COALESCE(SUM(audio_size_bytes),0) b "
        "FROM meetings").fetchone()
    print(f"  TOTAL: {t['c']} meetings, {t['s'] or 0} speeches, "
          f"{(t['b'] or 0)/1e9:.2f} GB audio")


def cmd_sync(conn: sqlite3.Connection, lock: threading.Lock,
             cookies: CookieHolder, want_audio: bool,
             scan_concurrency: int, audio_concurrency: int,
             from_date: str, to_date: str,
             sessions_filter: set[str] | None,
             groups_filter: set[str] | None) -> bool:
    print(f"[discover] listing ft.dk webtv from {from_date} to {to_date}...",
          file=sys.stderr)
    try:
        discovered = discover_meetings(cookies, from_date, to_date)
    except CookieExpired as e:
        print(f"[discover] aborted -- {e}", file=sys.stderr)
        return False
    all_groups = sorted({g for _, g, _ in discovered})
    print(f"[discover] {len(discovered)} meetings across {len(all_groups)} "
          f"groups: {all_groups}", file=sys.stderr)
    if sessions_filter:
        discovered = [d for d in discovered if d[0] in sessions_filter]
    if groups_filter:
        discovered = [d for d in discovered if d[1] in groups_filter]
    if sessions_filter or groups_filter:
        print(f"[discover] {len(discovered)} after filters", file=sys.stderr)

    new_l, retry_l, skipped = plan_scan_work(conn, discovered)
    msg = f"[scan] {len(new_l)} new, {len(retry_l)} retries"
    if skipped:
        msg += f", {skipped} skipped (re-checked < {RETRY_MIN_AGE_DAYS}d ago)"
    print(msg, file=sys.stderr)
    grand: dict[str, int] = {}
    scan_ok = True
    try:
        if retry_l:
            scan_meetings(conn, lock, retry_l, cookies, grand,
                          scan_concurrency, "retry ")
        if new_l:
            scan_meetings(conn, lock, new_l, cookies, grand, scan_concurrency)
    except CookieExpired as e:
        scan_ok = False
        print(f"[scan] aborted -- {e}", file=sys.stderr)
    print(f"[scan] {grand}", file=sys.stderr)

    if want_audio:
        download_audio_phase(conn, lock, audio_concurrency)
    return scan_ok


def cmd_single(conn: sqlite3.Connection, lock: threading.Lock,
               url: str, cookies: CookieHolder, want_audio: bool) -> None:
    m = FT_PATH_RE.search(urllib.parse.urlparse(url).path)
    if not m:
        sys.exit(f"Not a ft.dk webtv URL: {url}")
    session, group, slug = m.group(1), m.group(2).lower(), m.group(3)
    mid = meeting_id(session, group, slug)
    tag = scan_one(conn, lock, session, group, slug, cookies)
    print(f"{session}/{group}/{slug}: {tag}", file=sys.stderr)
    if not want_audio:
        return
    row = conn.execute(
        "SELECT reference_id, audio_path FROM meetings WHERE id=?", (mid,)
    ).fetchone()
    if row and row["reference_id"] and not row["audio_path"]:
        AUDIO_DIR.mkdir(parents=True, exist_ok=True)
        _, a_tag, mb = download_one_audio(conn, lock, mid, row["reference_id"])
        print(f"  audio: {a_tag}" + (f" ({mb} MB)" if mb else ""), file=sys.stderr)


# --- main --------------------------------------------------------------------

def resolve_cookie(args) -> tuple[str, str, str | None]:
    """Return (cookie, source_label, browser_name). Exits if nothing works."""
    cookie, browser = cookie_from_browser(args.browser)
    src = f"browser:{browser}" if cookie else ""
    if not cookie and args.cookie:
        cookie, src = args.cookie, "env/--cookie"
    if not cookie and not args.no_auto_refresh:
        print("no cookie found; opening ft.dk to trigger browser solve...",
              file=sys.stderr)
        cookie, browser = refresh_cookie(args.browser, "")
        if cookie:
            src = f"browser:{browser} (auto-refreshed)"
    if not cookie:
        sys.exit("No ft.dk cookie available. Open "
                 f"{REFRESH_URL} in Chrome once so it can solve the Cloudflare\n"
                 "challenge, then re-run. Or set FTDK_COOKIE='cf_clearance=...' in .env.")
    return cookie, src, browser


def main() -> None:
    load_env()
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--url", help="Fetch one meeting by ft.dk webtv URL")
    ap.add_argument("--from", dest="from_date", default=DISCOVERY_FROM,
                    help=f"Earliest date DD-MM-YYYY (default: {DISCOVERY_FROM})")
    ap.add_argument("--to", dest="to_date",
                    help="Latest date DD-MM-YYYY (default: today)")
    ap.add_argument("--sessions", nargs="+", help="Filter to these sessions")
    ap.add_argument("--groups", nargs="+",
                    help="Filter to these groups (default: all discovered, 54+)")
    ap.add_argument("--no-audio", action="store_true", help="Don't download audio")
    ap.add_argument("--audio-only", action="store_true",
                    help="Skip discovery + scanning; only download audio for rows "
                         "already in the DB. Doesn't need a ft.dk cookie (Kaltura "
                         "isn't behind Cloudflare).")
    ap.add_argument("--scan-concurrency", type=int, default=SCAN_CONCURRENCY,
                    help=f"Parallel page fetches in Phase 1 (default: {SCAN_CONCURRENCY})")
    ap.add_argument("--audio-concurrency", type=int, default=AUDIO_CONCURRENCY,
                    help=f"Parallel audio downloads in Phase 2 (default: {AUDIO_CONCURRENCY})")
    ap.add_argument("--cookie", default=os.environ.get("FTDK_COOKIE", ""),
                    help="Cookie fallback if browser lookup fails")
    ap.add_argument("--browser",
                    help=f"Read cookies from this browser (default: try {list(BROWSER_ORDER)})")
    ap.add_argument("--no-auto-refresh", action="store_true",
                    help="Don't open a browser tab when the cookie goes stale")
    ap.add_argument("--stats", action="store_true", help="Print DB stats and exit")
    ap.add_argument("--db", default=str(DB_PATH), help=f"SQLite path (default: {DB_PATH})")
    args = ap.parse_args()

    conn = open_db(Path(args.db))
    lock = threading.Lock()
    if args.stats:
        cmd_stats(conn)
        return

    if args.audio_only:
        download_audio_phase(conn, lock, args.audio_concurrency)
        cmd_stats(conn)
        return

    cookie, src, browser = resolve_cookie(args)
    print(f"cookie source: {src}", file=sys.stderr)
    cookies = CookieHolder(cookie, browser,
                           auto=src.startswith("browser") and not args.no_auto_refresh)
    want_audio = not args.no_audio

    if args.url:
        try:
            cmd_single(conn, lock, args.url, cookies, want_audio)
        except CookieExpired as e:
            sys.exit(str(e))
        return

    sessions = set(args.sessions) if args.sessions else None
    groups = {g.lower() for g in args.groups} if args.groups else None
    to_date = args.to_date or datetime.now().strftime("%d-%m-%Y")

    scan_ok = cmd_sync(conn, lock, cookies, want_audio,
                       args.scan_concurrency, args.audio_concurrency,
                       args.from_date, to_date, sessions, groups)
    cmd_stats(conn)
    if not scan_ok:
        sys.exit(2)


if __name__ == "__main__":
    main()

