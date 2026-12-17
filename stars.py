#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
stars.py - Pro Downloader for Termux
By Joseph Ak23 | Version 1.0 (Performance Enhanced)
Launch with: stars

CHANGELOG v1.0:
- Professional queue.Queue with priority support
- ThreadPoolExecutor for parallel downloads (up to 3 concurrent)
- Auto speed-test to tune concurrent fragments
- Battery-aware adaptive sleep intervals
- Clipboard debounce (300ms) + deduplication
- Fast file discovery via os.scandir + glob
- lru_cache for URL resolution & platform detection
- Reduced subprocess calls via path caching
- Memory-optimized streaming (256KB chunks)
- Connection pooling & session reuse
- Download semaphore to prevent overload
- Advanced Playlist Menu: MP3/OPUS entire playlist & selective custom video extraction with format selection.
"""
import os
import sys
import time
import json
import shutil
import sqlite3
import re
import shlex
import hashlib
import subprocess
import threading
import queue
import glob
from datetime import datetime
from urllib.parse import urlparse, unquote
from dataclasses import dataclass, asdict
from typing import Optional, List, Dict, Tuple, Any
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed
from functools import lru_cache, wraps

# ---------------------------------------------------------------------------
# AUTO-INSTALL MISSING PACKAGES
# ---------------------------------------------------------------------------

def _ensure_requests():
    try:
        import requests
        from requests.adapters import HTTPAdapter
        from urllib3.util.retry import Retry
    except ImportError:
        print("[*] Installing requests... please wait")
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "requests", "urllib3"], check=False)

_ensure_requests()
import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry

# ---------------------------------------------------------------------------
# PROFESSIONAL COLOR PALETTE
# ---------------------------------------------------------------------------

class C:
    R   = "\033[38;5;124m"
    G   = "\033[38;5;82m"
    Y   = "\033[1;38;5;220m"
    B   = "\033[38;5;38m"
    M   = "\033[38;5;124m"
    C = "\033[96m"
    W   = "\033[1;37m"
    D   = "\033[0m"
    BLD = "\033[1m"
    ORG = "\033[38;5;208m"
    GLD = "\033[38;5;220m"
    SLV = "\033[38;5;250m"
    PNK = "\033[38;5;213m"
    IND = "\033[38;5;124m"
    TEL = "\033[38;5;80m"
    DGR = "\033[38;5;240m"

# ---------------------------------------------------------------------------
# CONFIGURATION
# ---------------------------------------------------------------------------

CONFIG_FILE = os.path.expanduser("~/.doom23_config.json")
DB_FILE     = os.path.expanduser("~/.doom23_history.db")
COOKIES_DIR = os.path.expanduser("~/.doom23_cookies")

COOKIE_SEARCH_PATHS = [
    os.path.expanduser("~/.doom23_cookies"),
    "/sdcard/Download",
    "/sdcard/Downloads",
    "/sdcard/Documents",
    os.path.expanduser("~/downloads"),
    os.path.expanduser("~/storage/downloads"),
    os.path.expanduser("~/storage/shared/Download"),
    os.path.expanduser("~/storage/shared/Documents"),
    "/data/data/com.termux/files/home/storage/downloads",
    "/data/data/com.termux/files/home/storage/shared/Download",
]

COOKIE_PATTERNS = {
    "instagram": ["instagram", "insta", "ig"],
    "facebook":  ["facebook", "fb"],
    "youtube":   ["youtube", "yt"],
    "pinterest": ["pinterest", "pin"],
    "vk":        ["vk", "vkontakte"],
    "tiktok":    ["tiktok", "tt"],
    "twitter":   ["twitter", "x"],
}

def find_cookie_file(platform: str) -> Optional[str]:
    platform = platform.lower()
    keywords = COOKIE_PATTERNS.get(platform, [platform])
    for folder in COOKIE_SEARCH_PATHS:
        if not os.path.isdir(folder):
            continue
        try:
            with os.scandir(folder) as entries:
                for entry in entries:
                    if not entry.is_file():
                        continue
                    name_lower = entry.name.lower()
                    if not name_lower.endswith(".txt"):
                        continue
                    if any(kw in name_lower for kw in keywords):
                        try:
                            with open(entry.path, "r", encoding="utf-8", errors="ignore") as f:
                                first = f.readline(100)
                                if "Netscape" in first or "\t" in first or entry.stat().st_size > 200:
                                    return os.path.abspath(entry.path)
                        except Exception:
                            continue
        except Exception:
            continue
    return None

TMP_DIR = "/sdcard/Download/.doom_tmp"
if not os.path.exists("/sdcard/Download"):
    TMP_DIR = os.path.expanduser("~/doom23_tmp")

DL_BASE    = "/sdcard/Download"
DL_MUSIC   = "/sdcard/Download"
DL_VIDEOS  = "/sdcard/Download"
DL_REELS   = "/sdcard/Download"
DL_STORIES = "/sdcard/Download"
DL_IMAGES  = "/sdcard/Download"
DL_OTHER   = "/sdcard/Download"

@dataclass
class Config:
    download_dir:   str  = DL_BASE
    music_dir:      str  = DL_MUSIC
    videos_dir:     str  = DL_VIDEOS
    reels_dir:      str  = DL_REELS
    stories_dir:    str  = DL_STORIES
    images_dir:     str  = DL_IMAGES
    max_retries:    int  = 5
    concurrent:     int  = 4
    max_concurrent_downloads: int = 3
    max_file_mb:    int  = 8192
    notifications:  bool = True
    clipboard_mon:  bool = True
    tiktok_nowm:    bool = True
    yt_subs:        bool = False
    ig_user:        str  = ""
    ig_pass:        str  = ""
    user_agent:     str  = (
        "Mozilla/5.0 (Linux; Android 14; SM-S918B) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/120.0.0.0 Mobile Safari/537.36"
    )
    # v5.0: Battery settings
    battery_low_threshold: int = 15
    battery_save_mode: bool = False
    # v5.0: Speed tuning
    auto_tune_speed: bool = True
    chunk_size: int = 262144  # 256KB

    @classmethod
    def load(cls) -> "Config":
        try:
            if os.path.exists(CONFIG_FILE):
                with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                    data = json.load(f)
                    # Filter to only valid fields
                    valid = {k: v for k, v in data.items() if k in cls.__dataclass_fields__}
                    return cls(**valid)
        except Exception:
            pass
        return cls()

    def save(self):
        try:
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump(asdict(self), f, indent=2)
        except Exception:
            pass

CFG = Config.load()

# ---------------------------------------------------------------------------
# FILE SIZE FORMATTER
# ---------------------------------------------------------------------------

def format_size_mb(size_mb: float) -> str:
    if size_mb < 1.0:
        size_kb = size_mb * 1024.0
        return f"{size_kb:.1f} KB"
    elif size_mb <= 999.0:
        return f"{size_mb:.1f} MB"
    else:
        size_gb = size_mb / 1024.0
        return f"{size_gb:.2f} GB"

# ---------------------------------------------------------------------------
# SMART DIRECT FILE NAME GENERATOR
# ---------------------------------------------------------------------------

def get_clean_direct_name(url: str) -> str:
    parsed = urlparse(url)
    domain = parsed.netloc.lower().replace("www.", "").split(".")[0] or "Direct"
    orig_name = os.path.basename(parsed.path)
    orig_name = unquote(orig_name).strip()
    stem, ext = os.path.splitext(orig_name)
    if not ext:
        ext = ".bin"
    stem = Security.safe_name(stem)
    is_random = len(stem) < 5 or re.match(r"^[0-9a-fA-F\-_]+$", stem)
    url_hash = hashlib.md5(url.encode("utf-8")).hexdigest()[:6]
    if is_random:
        return f"{domain.capitalize()}_{url_hash}{ext}"
    else:
        return f"{domain.capitalize()}_{stem[:50]}_{url_hash}{ext}"

# ---------------------------------------------------------------------------
# URL RESOLVER (FIXED: Cache + LRU)
# ---------------------------------------------------------------------------

class URLResolver:
    """Resolves short URLs with HEAD request + caching"""
    _session: Optional[requests.Session] = None
    _cache: Dict[str, str] = {}
    _lock = threading.Lock()
    _cache_hits = 0
    _cache_misses = 0

    @classmethod
    def _get_session(cls) -> requests.Session:
        if cls._session is None:
            cls._session = requests.Session()
            adapter = HTTPAdapter(
                pool_connections=10,
                pool_maxsize=20,
                max_retries=Retry(2, backoff_factor=0.3)
            )
            cls._session.mount("https://", adapter)
            cls._session.mount("http://", adapter)
        return cls._session

    @classmethod
    @lru_cache(maxsize=256)
    def resolve(cls, url: str, timeout: int = 10) -> str:
        """Resolve short URLs via HEAD with redirect following. LRU cached."""
        with cls._lock:
            if url in cls._cache:
                cls._cache_hits += 1
                return cls._cache[url]
            cls._cache_misses += 1
        try:
            session = cls._get_session()
            r = session.head(url, headers={"User-Agent": CFG.user_agent},
                              allow_redirects=True, timeout=timeout, stream=True)
            final = r.url
            r.close()
            with cls._lock:
                cls._cache[url] = final
            return final
        except Exception:
            return url

    @classmethod
    def stats(cls) -> str:
        total = cls._cache_hits + cls._cache_misses
        if total == 0:
            return "0%"
        return f"{cls._cache_hits / total * 100:.0f}%"

# ---------------------------------------------------------------------------
# SPEED TEST & AUTO-TUNE
# ---------------------------------------------------------------------------

class SpeedTuner:
    """Auto-tune download parameters based on connection speed"""
    _last_test: Optional[float] = None
    _speed_mbps: float = 0.0
    _lock = threading.Lock()

    @classmethod
    def test(cls, url: str = "https://speed.cloudflare.com/__down?bytes=250000") -> float:
        """Quick 250KB speed test, returns Mbps"""
        with cls._lock:
            if cls._last_test and (time.time() - cls._last_test) < 300:
                return cls._speed_mbps
        try:
            session = URLResolver._get_session()
            t0 = time.time()
            r = session.get(url, stream=True, timeout=15)
            r.raise_for_status()
            total = 0
            for chunk in r.iter_content(chunk_size=65536):
                total += len(chunk)
                if total >= 250000:
                    break
            r.close()
            elapsed = time.time() - t0
            mbps = (total * 8 / elapsed) / 1_000_000
            with cls._lock:
                cls._speed_mbps = mbps
                cls._last_test = time.time()
            return mbps
        except Exception:
            return 0.0

    @classmethod
    def get_concurrent_fragments(cls) -> int:
        """Return optimal fragment count based on speed"""
        speed = cls._speed_mbps
        if speed > 50:
            return 10
        elif speed > 20:
            return 8
        elif speed > 10:
            return 6
        elif speed > 5:
            return 4
        return 3

    @classmethod
    def get_workers(cls) -> int:
        """Return optimal ThreadPool workers"""
        speed = cls._speed_mbps
        if speed > 50:
            return 4
        elif speed > 20:
            return 3
        return 2

# ---------------------------------------------------------------------------
# BATTERY MANAGER
# ---------------------------------------------------------------------------

class BatteryManager:
    """Adaptive battery-aware operation manager"""
    _last_level: int = 100
    _last_check: float = 0
    _lock = threading.Lock()

    @classmethod
    def get_level(cls) -> int:
        with cls._lock:
            if time.time() - cls._last_check < 30:
                return cls._last_level
        level = 100
        plugged = False
        if shutil.which("termux-battery-status"):
            try:
                res = subprocess.run(["termux-battery-status"], capture_output=True, text=True, timeout=2)
                data = json.loads(res.stdout)
                plugged = data.get("plugged") != "UNPLUGGED"
                level = data.get("percentage", 100)
            except Exception:
                pass
        with cls._lock:
            cls._last_level = level
            cls._last_check = time.time()
        return 100 if plugged else level

    @classmethod
    def is_low(cls) -> bool:
        return cls.get_level() < CFG.battery_low_threshold

    @classmethod
    def get_sleep_interval(cls) -> float:
        """Adaptive sleep: faster when plugged, slower when low battery"""
        level = cls.get_level()
        if level > 80:
            return 1.0
        elif level > 50:
            return 1.5
        elif level > 20:
            return 2.5
        return 5.0

    @classmethod
    def get_clipboard_interval(cls) -> float:
        level = cls.get_level()
        if level > 50:
            return 1.5
        elif level > 20:
            return 2.5
        return 4.0

# ---------------------------------------------------------------------------
# SETUP
# ---------------------------------------------------------------------------

def setup_environment():
    dirs = [
        CFG.download_dir, CFG.music_dir, CFG.videos_dir,
        CFG.reels_dir, CFG.stories_dir, CFG.images_dir,
        TMP_DIR, COOKIES_DIR
    ]
    for d in dirs:
        os.makedirs(d, exist_ok=True)

    script_path = os.path.abspath(__file__)
    bashrc = os.path.expanduser("~/.bashrc")
    alias_line = f'alias doom="python3 {script_path}"\n'
    try:
        existing = open(bashrc).read() if os.path.exists(bashrc) else ""
        if "alias doom=" not in existing:
            with open(bashrc, "a") as f:
                f.write(f"\n# doom launcher\n{alias_line}")
    except Exception:
        pass

    usr_bin = "/data/data/com.termux/files/usr/bin"
    launcher = os.path.join(usr_bin, "doom")
    try:
        if os.path.isdir(usr_bin) and not os.path.exists(launcher):
            with open(launcher, "w") as f:
                f.write(f"#!/bin/bash\npython3 {script_path} \"$@\"\n")
            os.chmod(launcher, 0o755)
    except Exception:
        pass

# Cache for dependency checks
_deps_cache: Optional[Dict[str, bool]] = None
_deps_cache_time: float = 0

def check_deps() -> Dict[str, bool]:
    global _deps_cache, _deps_cache_time
    if _deps_cache and (time.time() - _deps_cache_time) < 60:
        return _deps_cache.copy()
    status = {}
    try:
        import yt_dlp
        status["yt-dlp"] = True
    except ImportError:
        status["yt-dlp"] = False
    try:
        import gallery_dl
        status["gallery-dl"] = True
    except ImportError:
        status["gallery-dl"] = False
    status["ffmpeg"] = bool(shutil.which("ffmpeg"))
    status["termux-api"] = bool(shutil.which("termux-notification"))
    _deps_cache = status
    _deps_cache_time = time.time()
    return status

def install_missing_deps(status: Dict[str, bool]):
    if not status.get("yt-dlp"):
        print(f"{C.Y}[*] Installing yt-dlp...{C.D}")
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "-U", "yt-dlp"], check=False)
    if not status.get("gallery-dl"):
        print(f"{C.Y}[*] Installing gallery-dl...{C.D}")
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "-U", "gallery-dl"], check=False)
    if not status.get("ffmpeg"):
        print(f"{C.Y}[*] Installing ffmpeg via pkg...{C.D}")
        subprocess.run(["pkg", "install", "ffmpeg", "-y"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    if not status.get("termux-api"):
        print(f"{C.Y}[*] Installing termux-api via pkg...{C.D}")
        subprocess.run(["pkg", "install", "termux-api", "-y"], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, check=False)
    # Invalidate cache
    global _deps_cache
    _deps_cache = None

# ---------------------------------------------------------------------------
# NOTIFICATIONS
# ---------------------------------------------------------------------------

class Notifier:
    _api_ok: Optional[bool] = None

    @classmethod
    def _check(cls) -> bool:
        if not CFG.notifications:
            return False
        if cls._api_ok is None:
            cls._api_ok = bool(shutil.which("termux-notification"))
        return cls._api_ok

    @classmethod
    def _send(cls, title: str, content: str, led: str = "8800FF",
              sound: bool = False, vibrate: int = 0,
              buttons: Optional[List[Tuple[str, str]]] = None,
              image: Optional[str] = None):
        if not cls._check():
            return
        cmd = [
            "termux-notification",
            "--title", title[:60],
            "--content", content[:200],
            "--id", "doom23_notify",
            "--led-color", led,
            "--priority", "high",
        ]
        if sound:
            cmd += ["--sound"]
        if vibrate > 0:
            cmd += ["--vibrate", str(vibrate)]
        if buttons:
            for i, (lbl, act) in enumerate(buttons[:3], 1):
                cmd += [f"--button{i}", lbl[:20], f"--button{i}-action", act]
        if image and os.path.exists(image):
            cmd += ["--image-path", os.path.abspath(image)]
        try:
            subprocess.run(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=4)
        except Exception:
            pass

    @classmethod
    def done(cls, filename: str, size_mb: float, file_path: str, thumb: Optional[str] = None):
        escaped = shlex.quote(file_path)
        size_str = format_size_mb(size_mb)
        TERMUX_OPEN = "/data/data/com.termux/files/usr/bin/termux-open"
        TERMUX_SHARE = "/data/data/com.termux/files/usr/bin/termux-share"
        cls._send(
            title="Download Complete",
            content=f"{filename[:40]} ({size_str})",
            led="00FF44",
            sound=True,
            vibrate=300,
            buttons=[
                ("Open", f"{TERMUX_OPEN} {escaped}"),
                ("Share", f"{TERMUX_SHARE} {escaped}"),
            ],
            image=thumb,
        )

    @classmethod
    def fail(cls, reason: str):
        cls._send(
            title="Download Failed",
            content=reason[:150],
            led="FF2200",
            sound=True,
            vibrate=200,
        )

    @classmethod
    def info(cls, title: str, msg: str):
        cls._send(title=title, content=msg, led="0066FF", sound=False, vibrate=0)

    @classmethod
    def batch_done(cls, count: int, total_mb: float):
        cls._send(
            title="Batch Download Complete",
            content=f"{count} files done ({format_size_mb(total_mb)})",
            led="00FF44",
            sound=True,
            vibrate=200,
        )

# ---------------------------------------------------------------------------
# SECURITY
# ---------------------------------------------------------------------------

class Security:
    _BLOCKED = {"file", "ftp", "sftp", "ssh", "telnet", "mailto", "data", "javascript"}
    _PRIVATE = [
        re.compile(r"^10\."), re.compile(r"^127\."), re.compile(r"^192\.168\."),
        re.compile(r"^172\.(1[6-9]|2\d|3[01])\."),
    ]

    @classmethod
    def validate(cls, url: str) -> Tuple[bool, str]:
        if not url or not isinstance(url, str):
            return False, "Empty URL"
        url = url.strip()
        if not url.startswith(("http://", "https://")):
            return False, "Must start with http:// or https://"
        try:
            p = urlparse(url)
        except Exception:
            return False, "Malformed URL"
        if p.scheme in cls._BLOCKED:
            return False, f"Blocked scheme: {p.scheme}"
        h = p.hostname or ""
        if h in ("localhost", "127.0.0.1", "0.0.0.0", "::1"):
            return False, "Localhost blocked"
        for pat in cls._PRIVATE:
            if pat.match(h):
                return False, "Private IP blocked"
        if len(url) > 4096:
            return False, "URL too long"
        return True, ""

    @classmethod
    def safe_name(cls, name: str, max_len: int = 120) -> str:
        if not name:
            return f"doom_{int(time.time())}"
        name = re.sub(r'[\\/:*?"<>|]', "_", name)
        name = re.sub(r"\s+", " ", name).strip()
        name = name.lstrip(".")
        if len(name) > max_len:
            stem, ext = os.path.splitext(name)
            name = stem[:max_len - len(ext)] + ext
        return name or f"doom_{int(time.time())}"

    @classmethod
    def disk_ok(cls, path: str, need_mb: int = 200) -> bool:
        try:
            free = shutil.disk_usage(path).free / 1048576
            return free >= need_mb
        except Exception:
            return True

# ---------------------------------------------------------------------------
# DATABASE (Thread-safe WAL + RLock)
# ---------------------------------------------------------------------------

class DB:
    def __init__(self, path: str):
        self.path = path
        self._lock = threading.RLock()
        self._init()

    def _init(self):
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.execute("PRAGMA journal_mode=WAL")
                c.execute("PRAGMA synchronous=NORMAL")
                c.execute("PRAGMA temp_store=MEMORY")
                c.execute("PRAGMA cache_size=10000")
                c.execute("""CREATE TABLE IF NOT EXISTS history (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    url TEXT, filename TEXT, path TEXT,
                    size_mb REAL, status TEXT, error TEXT,
                    platform TEXT, ctype TEXT,
                    created TEXT, finished TEXT,
                    retry INTEGER DEFAULT 0,
                    format_id TEXT,
                    scheduled_time TEXT,
                    resume_path TEXT,
                    resume_pos INTEGER DEFAULT 0
                )""")
                c.execute("CREATE INDEX IF NOT EXISTS h_url ON history(url)")
                c.execute("CREATE INDEX IF NOT EXISTS h_status ON history(status)")
                c.execute("CREATE INDEX IF NOT EXISTS h_scheduled ON history(scheduled_time)")
                c.commit()

    def add(self, url: str, platform: str, ctype: str) -> int:
        with self._lock:
            with sqlite3.connect(self.path) as c:
                cur = c.execute(
                    "INSERT INTO history (url, platform, ctype, status, created) VALUES (?,?,?,'pending',?)",
                    (url, platform, ctype, datetime.now().isoformat())
                )
                c.commit()
                return cur.lastrowid or 0

    def done(self, rid: int, path: str, size_mb: float):
        name = os.path.basename(path)
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.execute(
                    "UPDATE history SET status='done', filename=?, path=?, size_mb=?, finished=? WHERE id=?",
                    (name, path, size_mb, datetime.now().isoformat(), rid)
                )
                c.commit()

    def fail(self, rid: int, error: str):
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.execute(
                    "UPDATE history SET status='failed', error=?, finished=? WHERE id=?",
                    (error[:300], datetime.now().isoformat(), rid)
                )
                c.commit()

    def increment_retry(self, rid: int) -> int:
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.execute("UPDATE history SET retry = retry + 1 WHERE id=?", (rid,))
                c.commit()
                row = c.execute("SELECT retry FROM history WHERE id=?", (rid,)).fetchone()
                return row[0] if row else 0

    def history(self, limit: int = 30) -> List[Dict]:
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.row_factory = sqlite3.Row
                return [dict(r) for r in c.execute(
                    "SELECT * FROM history ORDER BY id DESC LIMIT ?", (limit,)
                ).fetchall()]

    def failed_urls(self, limit: int = 10) -> List[Dict]:
        with self._lock:
            with sqlite3.connect(self.path) as c:
                c.row_factory = sqlite3.Row
                return [dict(r) for r in c.execute(
                    "SELECT * FROM history WHERE status='failed' AND retry < 3 ORDER BY id DESC LIMIT ?", (limit,)
                ).fetchall()]

    def stats(self) -> Dict[str, int]:
        with self._lock:
            with sqlite3.connect(self.path) as c:
                total = c.execute("SELECT COUNT(*) FROM history").fetchone()[0]
                done = c.execute("SELECT COUNT(*) FROM history WHERE status='done'").fetchone()[0]
                failed = c.execute("SELECT COUNT(*) FROM history WHERE status='failed'").fetchone()[0]
                return {"total": total, "done": done, "failed": failed}

# ---------------------------------------------------------------------------
# PLATFORM DETECTION (LRU Cached) - FIXED FOR PINTEREST & SHORT URLS
# ---------------------------------------------------------------------------

PLATFORM_MAP: Dict[str, Tuple[str, str]] = {
    "youtube.com":    ("youtube", "video"),
    "youtu.be":       ("youtube", "video"),
    "tiktok.com":     ("tiktok",  "video"),
    "vm.tiktok.com":  ("tiktok",  "video"),
    "vt.tiktok.com":  ("tiktok",  "video"),
    "instagram.com":  ("instagram","auto"),
    "instagr.am":     ("instagram","auto"),
    "facebook.com":   ("facebook", "video"),
    "facebook.com":   ("facebook", "share"),
    "facebook.com":   ("facebook", "story"),
    "fb.watch":       ("facebook", "video"),
    "fb.gg":          ("facebook", "video"),
    "twitter.com":    ("twitter",  "video"),
    "x.com":          ("twitter",  "video"),
    "t.co":           ("twitter",  "video"),
    "reddit.com":     ("reddit",   "video"),
    "redd.it":        ("reddit",   "video"),
    "v.redd.it":      ("reddit",   "video"),
    "pinterest.com":  ("pinterest","image"),
    "pin.it":         ("pinterest","image"),
    "linkedin.com":   ("linkedin", "video"),
    "snapchat.com":   ("snapchat", "story"),
    "twitch.tv":      ("twitch",   "video"),
    "clips.twitch.tv":("twitch",   "clip"),
    "vimeo.com":      ("vimeo",    "video"),
    "dailymotion.com":("dailymotion","video"),
    "dai.ly":         ("dailymotion","video"),
    "rumble.com":     ("rumble",   "video"),
    "soundcloud.com": ("soundcloud","audio"),
    "threads.net":    ("threads",  "post"),
    "bsky.app":       ("bluesky",  "post"),
    "ok.ru":          ("okru",     "video"),
    "vk.ru":        ("vk" ,       "audio"),
    "vk.com":         ("vk",       "video"),
    "vk.com":         ("vk",       "audio"),
    "bilibili.com":   ("bilibili", "video"),
    "b23.tv":         ("bilibili", "video"),
    "douyin.com":     ("douyin",   "video"),
    "kwai.com":       ("kwai",     "video"),
    "kuaishou.com":   ("kwai",     "video"),
}

# Priority domains - checked first before generic matching
PRIORITY_DOMAINS = {
    "pinterest": ["pinterest.", "pin.it"],
    "instagram": ["instagram.", "instagr.am"],
    "youtube": ["youtube.", "youtu.be"],
    "tiktok": ["tiktok.", "vm.tiktok.", "vt.tiktok."],
    "facebook": ["facebook.", "fb.watch", "fb.gg", "fb.me"],
    "twitter": ["twitter.", "x.com", "t.co"],
    "vk": ["vk.ru", "vk.com"],   # <-- أضف هاد
}

@lru_cache(maxsize=512)
def detect_platform(url: str) -> Tuple[str, str]:
    # FIX: Check original URL first for short URLs before resolving
    original_url = url.lower()
    
    # Priority check for short URLs and known domains
    for platform, domains in PRIORITY_DOMAINS.items():
        for domain in domains:
            if domain in original_url:
                # For pin.it, it's definitely pinterest
                if platform == "pinterest":
                    return "pinterest", "image"
                # For other platforms, continue to resolve but remember platform
                break
    
    # Now resolve redirects
    resolved = URLResolver.resolve(url)
    p = urlparse(resolved)
    domain = (p.netloc or "").lower().lstrip("www.")
    path = resolved.lower()
    
    # FIX: Check resolved URL against priority domains again
    for platform, domains in PRIORITY_DOMAINS.items():
        for d in domains:
            if d in domain or d in path:
                if platform == "pinterest":
                    return "pinterest", "image"
                elif platform == "instagram":
                    if "/reels/" in path or "/reel/" in path:
                        return "instagram", "reels"
                    if "/stories/" in path:
                        return "instagram", "stories"
                    if "/p/" in path or "/tv/" in path:
                        return "instagram", "post"
                    return "instagram", "auto"
                elif platform == "youtube":
                    return "youtube", "video"
                elif platform == "tiktok":
                    return "tiktok", "video"
                elif platform == "facebook":
                    if "/reel" in path or "/watch" in path or "/share/r/" in path or "fb.watch" in domain or "/videos/" in path:
                        return "facebook", "video"
                    if "/photo" in path or "/media/" in path:
                        return "facebook", "image"
                    return "facebook", "video"
                elif platform == "twitter":
                    return "twitter", "video"

    # Generic PLATFORM_MAP check
    for key, val in PLATFORM_MAP.items():
        if key in domain:
            return val
    
    return "direct", "direct"

def output_dir(platform: str, ctype: str) -> str:
    if ctype == "audio" or platform == "soundcloud":
        return CFG.music_dir
    elif ctype == "image" or platform == "pinterest":
        return CFG.images_dir
    elif ctype in ("reels", "shorts"):
        return CFG.reels_dir
    elif ctype == "stories":
        return CFG.stories_dir
    elif ctype == "video":
        return CFG.videos_dir
    return CFG.download_dir

# ---------------------------------------------------------------------------
# PROGRESS BAR
# ---------------------------------------------------------------------------

class Bar:
    _name: str = ""
    _size: str = ""

    @classmethod
    def set_meta(cls, name: str = "", size: str = ""):
        cls._name = name[:30].strip() if name else cls._name
        cls._size = size if size else cls._size

    @classmethod
    def update(cls, percent: float, speed: str = "", eta: str = "", size: str = ""):
        pct_str = f"{percent:.1f}%"
        line = f"\r\033[K{C.Y}  {C.BLD}PROGRESS:{C.D} {C.G}{pct_str}{C.D}"
        if speed:
            line += f" {C.W}|{C.D} {C.Y}at {speed}{C.D}"
        if eta:
            line += f" {C.C}ETA {eta}{C.D}"
        sys.stdout.write(line)
        sys.stdout.flush()

    @classmethod
    def clear(cls):
        sys.stdout.write("\r\033[K")
        sys.stdout.flush()

    @classmethod
    def done_line(cls, name: str, size_mb: float, file_path: str, elapsed: float):
        cls.clear()
        cls._name = ""
        cls._size = ""
        ext = os.path.splitext(file_path)[1].lstrip(".").upper() or "FILE"
        size_str = format_size_mb(size_mb)
        print(f"  {C.G}  {name}  ({size_str})  [{elapsed:.0f}s]{C.D}")
        print(f"  {C.W}Type:{C.D} {C.C}{ext}{C.D}   {C.W}Size:{C.D} {C.W}{size_str}{C.D}")
        print(f"  {C.W}Saved ->{C.D} {C.C}{file_path}{C.D}")

# ---------------------------------------------------------------------------
# YOUTUBE FORMAT MENU
# ---------------------------------------------------------------------------

YT_FORMATS = {
    "1":  ("bestaudio/best",                           "mp3",  "MP3  - Best Quality (Audio Only)"),
    "2":  ("bestaudio[ext=m4a]/bestaudio/best",        "m4a",  "M4A  - Best Quality (Audio, AAC)"),
    "3":  ("bestaudio[ext=opus]/bestaudio/best",       "opus", "OPUS - Best Quality (Audio, Opus)"),
    "4":  ("bestvideo[height<=360]+bestaudio/best[height<=360]", "mp4", "MP4  - 360p"),
    "5":  ("bestvideo[height<=480]+bestaudio/best[height<=480]", "mp4", "MP4  - 480p"),
    "6":  ("bestvideo[height<=720]+bestaudio/best[height<=720]", "mp4", "MP4  - 720p  HD"),
    "7":  ("bestvideo[height<=1080]+bestaudio/best[height<=1080]","mp4","MP4  - 1080p Full HD"),
    "8":  ("bestvideo[height<=1440]+bestaudio/best[height<=1440]","mp4","MP4  - 1440p 2K"),
    "9":  ("bestvideo[height<=2160]+bestaudio/best[height<=2160]","mp4","MP4  - 2160p 4K"),
    "10": ("bestvideo+bestaudio/best",                 "mp4",  "MP4  - Best Available Quality"),
    "11": ("bestvideo[ext=webm]+bestaudio[ext=webm]/bestvideo+bestaudio/best", "webm", "WebM - Best Quality"),
    "12": ("bestvideo+bestaudio/best",                 "mkv",  "MKV  - Best Quality"),
}

def youtube_menu(url: str) -> Tuple[str, str, str]:
    print(f"\n{C.G}{'-'*52}{C.D}")
    print(f"  {C.B}YouTube Download Options{C.D}")
    print(f"{C.G}{'-'*52}{C.D}")
    for k, (_, ext, label) in YT_FORMATS.items():
        icon = "M" if ext in ("mp3","m4a","opus") else "V"
        print(f"  {C.C}[{k:>2}]{C.D}  {icon}  {label}")
    print(f"{C.G}{'-'*52}{C.D}")
    while True:
        choice = safe_input(f"  {C.W}Choose format (1-12) [10]: {C.D}").strip() or "10"
        if choice in YT_FORMATS:
            fmt, ext, label = YT_FORMATS[choice]
            print(f"  {C.G}Selected: {label}{C.D}\n")
            return fmt, ext, DL_BASE
        print(f"  {C.R}Invalid choice - enter 1 to 12{C.D}")

# ---------------------------------------------------------------------------
# THUMBNAIL EXTRACT (Optimized)
# ---------------------------------------------------------------------------

def extract_thumb(file_path: str) -> Optional[str]:
    ext = os.path.splitext(file_path)[1].lower()
    base = os.path.basename(os.path.splitext(file_path)[0])
    if ext in (".jpg", ".jpeg", ".png", ".webp", ".gif"):
        if os.path.exists(file_path) and os.path.getsize(file_path) > 0:
            return os.path.abspath(file_path)
    id_m = re.search(r"\[([A-Za-z0-9_\-]{6,20})\]$", base)
    if id_m:
        vid_id = id_m.group(1)
        try:
            # v5.0: Use glob for faster matching
            for pattern in [f"{TMP_DIR}/*{vid_id}*.{e}" for e in ("jpg", "jpeg", "webp", "png")]:
                for candidate in glob.glob(pattern):
                    if os.path.getsize(candidate) > 0:
                        return os.path.abspath(candidate)
        except Exception:
            pass
    if ext in (".mp4", ".mkv", ".webm", ".mov", ".avi", ".flv") and shutil.which("ffmpeg"):
        thumb = os.path.join(TMP_DIR, f"thumb_{int(time.time())}.jpg")
        for ts in ("00:00:02", "00:00:00"):
            subprocess.run(
                ["ffmpeg", "-y", "-ss", ts, "-i", file_path,
                 "-vframes", "1", "-s", "480x480", "-q:v", "2", thumb],
                stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=15
            )
            if os.path.exists(thumb) and os.path.getsize(thumb) > 0:
                return os.path.abspath(thumb)
    return None

def _cleanup_thumb(path: Optional[str]):
    if path and os.path.exists(path) and ".doom_tmp" in path:
        try:
            os.remove(path)
        except Exception:
            pass

def cleanup_temp_files(dest_dir: str, base_name: str = ""):
    """Fast cleanup using glob and scandir"""
    removed = 0
    try:
        # Use glob for pattern matching
        for pattern in ["*.Part", "*.ytdl", "*.part-Frag*", "*.tmp"]:
            for fp in glob.glob(os.path.join(dest_dir, pattern)):
                if base_name and base_name not in os.path.basename(fp):
                    continue
                try:
                    os.remove(fp)
                    removed += 1
                except Exception:
                    pass
        # Cleanup old thumbs (>1 hour) using scandir (faster than listdir)
        now = time.time()
        with os.scandir(TMP_DIR) as it:
            for entry in it:
                if entry.is_file() and now - entry.stat().st_mtime > 3600:
                    try:
                        os.remove(entry.path)
                    except Exception:
                        pass
    except Exception:
        pass
    return removed

# ---------------------------------------------------------------------------
# CLIPBOARD MONITOR (v5.0: Debounce + Deduplication)
# ---------------------------------------------------------------------------

class Clipboard:
    def __init__(self):
        self._url_re = re.compile(r"https?://[a-zA-Z0-9][-a-zA-Z0-9.]*\.[a-zA-Z]{2,}\S*")
        self._ok = bool(shutil.which("termux-clipboard-get"))
        self._last = self.get()
        # v5.0: Debounce state
        self._last_url: Optional[str] = None
        self._last_url_time: float = 0
        self._seen_urls: deque = deque(maxlen=50)  # Deduplication ring

    def get(self) -> str:
        if not self._ok:
            return ""
        try:
            r = subprocess.run(["termux-clipboard-get"], capture_output=True, text=True, timeout=3)
            return r.stdout.strip() if r.returncode == 0 else ""
        except Exception:
            return ""

    def clear(self):
        if not self._ok:
            return
        try:
            subprocess.run(["termux-clipboard-set"], input=" ", text=True,
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=2)
        except Exception:
            pass

    def poll(self) -> Optional[str]:
        content = self.get()
        if not content or content == self._last:
            return None
        self._last = content
        m = self._url_re.search(content)
        if not m:
            return None
        url = m.group(0).rstrip('.,;:!?"\')')
        resolved = URLResolver.resolve(url)
        ok, _ = Security.validate(resolved)
        if not ok:
            return None

        # v5.0: Debounce - ignore same URL within 3 seconds
        now = time.time()
        if resolved == self._last_url and (now - self._last_url_time) < 3:
            return None
        # v5.0: Deduplication - ignore recently seen URLs
        if resolved in self._seen_urls:
            return None

        self._last_url = resolved
        self._last_url_time = now
        self._seen_urls.append(resolved)
        return resolved
#----—-------—---
#Get Video Info
#-------------—---
def get_video_info(url: str) -> Optional[Dict]:
    """جلب معلومات الفيديو كاملة قبل التحميل"""
    try:
        cmd = ["yt-dlp", "--no-warnings", "-j", "--no-download", url]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=30)
        if r.returncode != 0:
            return None
        lines = r.stdout.strip().split("\n")
        if not lines:
            return None
        return json.loads(lines[0])
    except Exception:
        return None

def format_duration(seconds: Optional[int]) -> str:
    if not seconds:
        return "?"
    if seconds < 60:
        return f"{seconds}s"
    elif seconds < 3600:
        return f"{seconds//60}:{seconds%60:02d}"
    else:
        h = seconds // 3600
        m = (seconds % 3600) // 60
        s = seconds % 60
        return f"{h}:{m:02d}:{s:02d}"

def format_number(n: Optional[int]) -> str:
    if n is None:
        return "0"
    if n >= 1_000_000_000:
        return f"{n/1_000_000_000:.1f}B"
    if n >= 1_000_000:
        return f"{n/1_000_000:.1f}M"
    if n >= 1_000:
        return f"{n/1_000:.1f}K"
    return str(n)

def show_video_info(info: Dict):
    """عرض معلومات الفيديو في الطرفية"""
    title = info.get("title", "Unknown")
    uploader = info.get("uploader", "Unknown")
    duration = info.get("duration", 0)
    upload_date = info.get("upload_date", "")
    view_count = info.get("view_count", 0)
    like_count = info.get("like_count", 0)
    webpage_url = info.get("webpage_url", "")
    thumbnail = info.get("thumbnail", "")
    
    date_str = f"{upload_date[:4]}-{upload_date[4:6]}-{upload_date[6:]}" if upload_date and len(upload_date) == 8 else upload_date
    
    print(f"\n{C.G}{'='*52}{C.D}")
    print(f"  {C.BLD}{C.W}📺 {title[:45]}{C.D}")
    print(f"  {C.C}👤 {uploader}{C.D}")
    print(f"  {C.Y}⏱  {format_duration(duration)}{C.D}")
    print(f"  {C.C}📅 {date_str}{C.D}")
    print(f"  {C.G}👁  {format_number(view_count)} views{C.D}")
    print(f"  {C.R}❤  {format_number(like_count)} likes{C.D}")
    print(f"  {C.SLV}🔗 {webpage_url[:50]}{C.D}")
    print(f"{C.G}{'='*52}{C.D}")

def preview_thumbnail(info: Dict):
    """تحميل ومعاينة الصورة المصغرة"""
    thumb_url = info.get("thumbnail", "")
    if not thumb_url:
        print(f"{C.Y}No thumbnail available.{C.D}")
        return
    try:
        session = URLResolver._get_session()
        r = session.get(thumb_url, timeout=15)
        r.raise_for_status()
        thumb_path = os.path.join(TMP_DIR, f"preview_{int(time.time())}.jpg")
        with open(thumb_path, "wb") as f:
            f.write(r.content)
        print(f"\n{C.C}Thumbnail: {thumb_path}{C.D}")
        termux_open = shutil.which("termux-open")
        if termux_open:
            print(f"{C.G}Opening preview...{C.D}")
            subprocess.run([termux_open, thumb_path], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        else:
            print(f"{C.Y}Install termux-api to preview images.{C.D}")
    except Exception as e:
        print(f"{C.Y}Thumbnail failed: {e}{C.D}")

def choose_quality(info: Dict) -> Tuple[str, str, Optional[float]]:
    """عرض الجودات الحقيقية وإرجاع الاختيار"""
    formats = info.get("formats", [])
    if not formats:
        print(f"{C.Y}No formats. Using best.{C.D}")
        return "best", "mp4", None
    
    video_formats = []
    for f in formats:
        if f.get("vcodec") != "none" and f.get("acodec") != "none":
            height = f.get("height", 0)
            ext = f.get("ext", "mp4")
            size = f.get("filesize") or f.get("filesize_approx")
            size_mb = size / 1048576 if size else None
            video_formats.append({
                "format_id": f["format_id"],
                "note": f.get("format_note", ""),
                "ext": ext,
                "height": height,
                "size_mb": size_mb,
                "fps": f.get("fps", 0),
                "vcodec": f.get("vcodec", "")[:10]
            })
    
    if not video_formats:
        return "best", "mp4", None
    
    video_formats.sort(key=lambda x: x["height"] or 0, reverse=True)
    
    print(f"\n{C.C}{C.BLD}  AVAILABLE QUALITIES{C.D}")
    print(f"{C.G}{'-'*52}{C.D}")
    print(f"  {C.W}{'ID':<4} {'Res':<8} {'Ext':<5} {'Size':<12} {'Codec':<10}{C.D}")
    print(f"{C.G}{'-'*52}{C.D}")
    
    for i, vf in enumerate(video_formats[:15], 1):
        size_str = f"{vf['size_mb']:.1f} MB" if vf['size_mb'] is not None else "Unknown"
        res = f"{vf['height']}p" if vf['height'] else "?"
        print(f"  {C.C}[{i:>2}]{C.D} {C.W}{res:<8}{C.D} {C.G}{vf['ext']:<5}{C.D} {C.Y}{size_str:<12}{C.D} {C.SLV}{vf['vcodec']:<10}{C.D}")
    
    print(f"  {C.C}[ A]{C.D} {C.W}{'Audio':<8}{C.D} {C.G}{'mp3':<5}{C.D} {C.Y}{'Best':<12}{C.D}")
    print(f"  {C.C}[ B]{C.D} {C.W}{'Best':<8}{C.D} {C.G}{'auto':<5}{C.D} {C.Y}{'Auto':<12}{C.D}")
    print(f"{C.G}{'-'*52}{C.D}")
    
    while True:
        choice = safe_input(f"  {C.W}Choose quality [B]: {C.D}").strip().upper() or "B"
        if choice == "B":
            return "bestvideo+bestaudio/best", "mp4", None
        elif choice == "A":
            return "bestaudio/best", "mp3", None
        try:
            idx = int(choice) - 1
            if 0 <= idx < len(video_formats[:15]):
                sel = video_formats[idx]
                return sel["format_id"], sel["ext"], sel["size_mb"]
        except ValueError:
            pass
        print(f"  {C.R}Invalid choice{C.D}")

def get_playlist_info(url: str) -> Optional[Dict]:
    try:
        cmd = ["yt-dlp", "--no-warnings", "-J", "--flat-playlist", "--skip-download", url]
        r = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        if r.returncode != 0:
            return None
        return json.loads(r.stdout)
    except Exception:
        return None

def playlist_menu(url: str) -> Tuple[str, str, Optional[str], Optional[str]]:
    info = get_playlist_info(url)
    if not info:
        print(f"{C.Y}Could not fetch playlist info.{C.D}")
        return "all", "", None, None
    
    entries = info.get("entries", [])
    count = len(entries) if entries else 0
    title = info.get("title", "Playlist")
    
    print(f"\n{C.G}{'='*52}{C.D}")
    print(f"  {C.BLD}{C.W}📋 {title[:40]}{C.D}")
    print(f"  {C.C}🎬 {count} videos{C.D}")
    print(f"{C.G}{'='*52}{C.D}")
    
    print(f"\n{C.C}{C.BLD}  PLAYLIST OPTIONS{C.D}")
    print(f"  {C.G}[1]{C.D} Download ALL ({count} videos)")
    print(f"  {C.G}[2]{C.D} Download RANGE (e.g., 1-10)")
    print(f"  {C.G}[3]{C.D} Download from INDEX")
    print(f"  {C.G}[4]{C.D} Single video only (skip playlist)")
    print(f"  {C.G}[5]{C.D} Download ALL as MP3 (Audio only)")
    print(f"  {C.G}[6]{C.D} Download ALL as OPUS (Audio only)")
    print(f"  {C.G}[7]{C.D} Show full playlist and select custom videos (e.g., 5,9,15)")
    print(f"  {C.R}[0]{C.D} Cancel")
    
    choice = safe_input(f"\n  {C.W}Choose [1]: {C.D}").strip() or "1"
    if choice == "0": return "cancel", "", None, None
    if choice == "4": return "no", "", None, None
    if choice == "1": return "all", "", None, None
    if choice == "2":
        rng = safe_input(f"  {C.W}Range (start-end): {C.D}").strip()
        return "range", rng, None, None
    if choice == "3":
        idx = safe_input(f"  {C.W}Start from: {C.D}").strip()
        return "from", f"{idx}-", None, None
    if choice == "5":
        return "all", "", "mp3", "bestaudio/best"
    if choice == "6":
        return "all", "", "opus", "bestaudio/best"
    if choice == "7":
        print(f"\n{C.C}{C.BLD}  PLAYLIST VIDEOS:{C.D}")
        for idx, entry in enumerate(entries, 1):
            v_title = entry.get("title", "Unknown Title")
            print(f"  {C.Y}[{idx:3d}]{C.D} {v_title[:50]}")
        
        custom_indices = safe_input(f"\n  {C.W}Enter video numbers separated by commas (e.g., 5,9,15): {C.D}").strip()
        custom_indices = "".join(custom_indices.split())
        
        # ASK FOR THE DESIRED FORMAT FOR THE SPECIFIED NUMBERS
        print(f"\n  {C.C}Select format for these selected videos:{C.D}")
        print(f"  {C.G}[1]{C.D} MP4 (Video)")
        print(f"  {C.G}[2]{C.D} MP3 (Audio)")
        print(f"  {C.G}[3]{C.D} OPUS (Audio)")
        fmt_choice = safe_input(f"  {C.W}Choose [1]: {C.D}").strip() or "1"
        
        if fmt_choice == "2":
            return "items", custom_indices, "mp3", "bestaudio/best"
        elif fmt_choice == "3":
            return "items", custom_indices, "opus", "bestaudio/best"
        else:
            return "items", custom_indices, None, None
        
    return "all", "", None, None

def channel_menu(url: str) -> Tuple[str, str, Optional[str], Optional[str]]:
    return playlist_menu(url)

def schedule_download(db: DB, url: str, delay_minutes: int, fmt: str = "", ext: str = ""):
    scheduled_time = datetime.now().timestamp() + (delay_minutes * 60)
    scheduled_iso = datetime.fromtimestamp(scheduled_time).isoformat()
    with db._lock:
        with sqlite3.connect(db.path) as c:
            c.execute(
                "INSERT INTO history (url, platform, ctype, status, created, scheduled_time, format_id) VALUES (?,?,?,'scheduled',?,?,?)",
                (url, "unknown", "unknown", datetime.now().isoformat(), scheduled_iso, fmt)
            )
            c.commit()
    print(f"\n{C.G}  ⏰ Scheduled in {delay_minutes} min ({scheduled_iso}){C.D}")
    print(f"  {C.C}  {url[:60]}{C.D}")

def check_scheduled_downloads(db: DB, engine: Any):
    now = datetime.now().isoformat()
    rows = []
    with db._lock:
        with sqlite3.connect(db.path) as c:
            rows = c.execute(
                "SELECT id, url, format_id FROM history WHERE status='scheduled' AND scheduled_time <= ?",
                (now,)
            ).fetchall()
            for row in rows:
                rid = row[0]
                c.execute("UPDATE history SET status='pending' WHERE id=?", (rid,))
            c.commit()
    for row in rows:
        rid, url, fmt = row
        print(f"\n{C.G}  ⏰ Running scheduled: {url[:50]}{C.D}")
        threading.Thread(target=engine.process, args=(url,), kwargs={"yt_fmt": fmt or None}, daemon=True).start()

def resume_pending_downloads(db: DB, engine: Any):
    with db._lock:
        with sqlite3.connect(db.path) as c:
            rows = c.execute(
                "SELECT id, url, format_id, retry FROM history WHERE status IN ('pending','downloading') AND retry < 3 ORDER BY id DESC"
            ).fetchall()
    if not rows:
        return
    print(f"\n{C.C}{C.BLD}  RESUMING DOWNLOADS{C.D}")
    print(f"  {C.Y}Found {len(rows)} incomplete download(s){C.D}\n")
    for row in rows:
        rid, url, fmt, retry = row
        print(f"  {C.C}Resuming: {url[:50]}... (attempt {retry+1}){C.D}")
        with db._lock:
            with sqlite3.connect(db.path) as c:
                c.execute("UPDATE history SET status='downloading', retry=? WHERE id=?", (retry+1, rid))
                c.commit()
        success = engine.process(url, yt_fmt=fmt or None, silent=True)
        if not success:
            print(f"  {C.R}Failed to resume.{C.D}")

# ---------------------------------------------------------------------------
# DOWNLOAD ENGINE (v5.0: ThreadPool + Semaphore + Optimized)
# ---------------------------------------------------------------------------

class Engine:
    def __init__(self, db: DB):
        self.db = db
        self._cancel = threading.Event()
        self._proc: Optional[subprocess.Popen] = None
        self._lock = threading.Lock()
        self._final_file: Optional[str] = None
        self._semaphore = threading.Semaphore(CFG.max_concurrent_downloads)
        self._executor: Optional[ThreadPoolExecutor] = None
        self._yt_dlp_path: Optional[str] = shutil.which("yt-dlp")
        self._gallery_dl_path: Optional[str] = shutil.which("gallery-dl")
        self._ffmpeg_path: Optional[str] = shutil.which("ffmpeg")
        self._aria2c_path: Optional[str] = shutil.which("aria2c")

    def cancel(self):
        self._cancel.set()
        if self._proc:
            try:
                self._proc.terminate()
            except Exception:
                pass

    def reset(self):
        self._cancel.clear()
        self._proc = None
        self._final_file = None

    def _get_clean_cookies(self, platform: str) -> Optional[str]:
        orig_file = os.path.join(COOKIES_DIR, f"{platform}.txt")
        if os.path.exists(orig_file):
            if platform != "instagram":
                return orig_file
            try:
                with open(orig_file, "r", encoding="utf-8", errors="ignore") as f:
                    lines = f.readlines()
                clean_lines = []
                for line in lines:
                    parts = line.split("\t")
                    if len(parts) >= 6 and parts[5].strip() == "wd":
                        continue
                    clean_lines.append(line)
                temp_cookies = os.path.join(TMP_DIR, "instagram_clean_cookies.txt")
                with open(temp_cookies, "w", encoding="utf-8") as f:
                    f.writelines(clean_lines)
                return temp_cookies
            except Exception:
                return orig_file

        discovered = find_cookie_file(platform)
        if discovered:
            print(f"  {C.C}🔍 Auto-found cookies: {os.path.basename(discovered)}{C.D}")
            if platform == "instagram":
                try:
                    with open(discovered, "r", encoding="utf-8", errors="ignore") as f:
                        lines = f.readlines()
                    clean_lines = []
                    for line in lines:
                        parts = line.split("\t")
                        if len(parts) >= 6 and parts[5].strip() == "wd":
                            continue
                        clean_lines.append(line)
                    temp_cookies = os.path.join(TMP_DIR, "instagram_clean_cookies.txt")
                    with open(temp_cookies, "w", encoding="utf-8") as f:
                        f.writelines(clean_lines)
                    return temp_cookies
                except Exception:
                    return discovered
            return discovered

        return None

    def _is_direct_file_url(self, url: str) -> bool:
        """Check if URL points to a direct file (not a webpage)"""
        parsed = urlparse(url)
        path_lower = parsed.path.lower()
        known_exts = (".jpg", ".jpeg", ".png", ".webp", ".gif", ".jfif", ".bmp",
                      ".mp4", ".mkv", ".webm", ".mov", ".avi", ".flv",
                      ".mp3", ".m4a", ".opus", ".ogg", ".wav", ".flac",
                      ".zip", ".rar", ".7z", ".tar", ".gz", ".pdf", ".apk",
                      ".bin", ".iso", ".dmg")
        return any(path_lower.endswith(ext) for ext in known_exts)

    def _is_valid_downloaded_file(self, path: str) -> bool:
        """Verify downloaded file is not HTML/error page"""
        if not os.path.exists(path) or not os.path.isfile(path):
            return False
        size = os.path.getsize(path)
        if size < 100:
            return False
        ext = os.path.splitext(path)[1].lower()
        html_exts = (".html", ".htm", ".txt", ".php", ".asp", ".jsp", ".bin")
        if ext in html_exts:
            try:
                with open(path, "rb") as f:
                    header = f.read(64)
                if b"<html" in header.lower() or b"<!doctype" in header.lower() or b"<!" in header:
                    return False
            except Exception:
                pass
            return False
        return True

    def _run_ytdlp(self, cmd: List[str], silent: bool = False) -> Tuple[bool, str]:
        err_lines: List[str] = []
        progress_args = [
            "--progress",
            "--progress-template",
            'download:{"pct":"%(progress._percent_str)s","speed":"%(progress._speed_str)s","eta":"%(progress._eta_str)s","total":"%(progress._total_bytes_str)s"}'
        ]
        print_args = ["--print", "after_move:filepath:%(filepath)s"]
        full_cmd = cmd + progress_args + print_args

        try:
            self._proc = subprocess.Popen(
                full_cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, bufsize=1, universal_newlines=True
            )
            for raw in self._proc.stdout:
                if self._cancel.is_set():
                    self._proc.terminate()
                    self._proc.wait(timeout=5)
                    return False, "Cancelled"
                line = re.sub(r"\033\[[0-9;]*m", "", raw).replace("\r", "").strip()
                if not line:
                    continue
                err_lines.append(line)
                if len(err_lines) > 60:
                    err_lines.pop(0)

                if line.startswith("filepath:"):
                    path = line.split("filepath:", 1)[1].strip()
                    if path.startswith(TMP_DIR):
                        continue
                    self._final_file = path
                    continue

                if '{"pct"' in line:
                    try:
                        json_str = line[line.find('{'):]
                        prog = json.loads(json_str)
                        pct_str = prog.get("pct", "0.0%")
                        pct_str = re.sub(r"\x1b\[[0-9;]*m|\033\[[0-9;]*m", "", pct_str).replace("%", "").strip()
                        pct = float(pct_str) if pct_str else 0.0
                        
                        speed = prog.get("speed", "")
                        speed = re.sub(r"\x1b\[[0-9;]*m|\033\[[0-9;]*m", "", speed).strip()
                        
                        eta = prog.get("eta", "")
                        eta = re.sub(r"\x1b\[[0-9;]*m|\033\[[0-9;]*m", "", eta).strip()
                        
                        size = prog.get("total", "")
                        size = re.sub(r"\x1b\[[0-9;]*m|\033\[[0-9;]*m", "", size).strip()
                        
                        if size and not silent:
                            Bar.set_meta(size=size)
                        if not silent:
                            Bar.update(pct, speed=speed, eta=eta)
                    except (json.JSONDecodeError, ValueError):
                        pass
                    continue

                if "[download]" in line and "%" in line and not line.startswith('{"'):
                    pct_m = re.search(r"(\d+(?:\.\d+)?)%", line)
                    sz_m = re.search(r"of\s+([\d.]+\s*(?:KiB|MiB|GiB|KB|MB|GB))", line)
                    spd_m = re.search(r"at\s+([\d.]+\s*(?:KiB|MiB|GiB|KB|MB|GB)/s)", line)
                    eta_m = re.search(r"ETA\s+(\d+:\d+)", line)
                    pct = float(pct_m.group(1)) if pct_m else 0.0
                    size = sz_m.group(1).replace(" ", "") if sz_m else ""
                    speed = spd_m.group(1).replace(" ", "") if spd_m else ""
                    text_eta = eta_m.group(1) if eta_m else ""
                    if size and not silent:
                        Bar.set_meta(size=size)
                    if not silent:
                        Bar.update(pct, speed=speed, eta=text_eta)
            self._proc.wait()
            if not silent:
                Bar.clear()
            if self._proc.returncode != 0:
                return False, "\n".join(err_lines[-8:])
            return True, ""
        except Exception as e:
            return False, str(e)
        finally:
            self._proc = None

    def _run_aria2c(self, url: str, dest_dir: str, filename: str, silent: bool = False) -> Tuple[bool, Optional[str], str]:
        """Download using aria2c with -x 16 -s 16 for maximum speed"""
        if not self._aria2c_path:
            return False, None, "aria2c not installed"
        
        dest_path = os.path.join(dest_dir, filename)
        n = 1
        while os.path.exists(dest_path):
            stem, ext = os.path.splitext(filename)
            dest_path = os.path.join(dest_dir, f"{stem}_{n}{ext}")
            n += 1
        
        cmd = [
            "aria2c",
            "-x", "16",
            "-s", "16",
            "-k", "1M",
            "--max-connection-per-server=16",
            "--min-split-size=1M",
            "--user-agent", CFG.user_agent,
            "--allow-overwrite=false",
            "--auto-file-renaming=false",
            "--file-allocation=none",
            "--summary-interval=1",
            "-d", dest_dir,
            "-o", os.path.basename(dest_path),
            url
        ]
        
        try:
            self._proc = subprocess.Popen(
                cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                text=True, bufsize=1, universal_newlines=True
            )
            
            for raw in self._proc.stdout:
                if self._cancel.is_set():
                    self._proc.terminate()
                    self._proc.wait(timeout=5)
                    try:
                        os.remove(dest_path)
                    except Exception:
                        pass
                    return False, None, "Cancelled"
                
                line = re.sub(r"\033\[[0-9;]*m", "", raw).replace("\r", "").strip()
                if not line:
                    continue
                
                pct_m = re.search(r"\((\d+(?:\.\d+)?)%\)", line)
                spd_m = re.search(r"DL:(\d+(?:\.\d+)?(?:[KMGT]iB|[KMG]B)/s)", line)
                eta_m = re.search(r"ETA:(\d+(?:[smhd])?)", line)
                
                pct = float(pct_m.group(1)) if pct_m else 0.0
                speed = spd_m.group(1) if spd_m else ""
                eta = eta_m.group(1) if eta_m else ""
                
                if not silent:
                    Bar.update(pct, speed=speed, eta=eta)
            
            self._proc.wait()
            if not silent:
                Bar.clear()
            
            if self._proc.returncode == 0 and os.path.exists(dest_path):
                if self._is_valid_downloaded_file(dest_path):
                    return True, dest_path, ""
                else:
                    try:
                        os.remove(dest_path)
                    except Exception:
                        pass
                    return False, None, "Downloaded file is invalid (HTML/error page)"
            else:
                return False, None, f"aria2c failed with code {self._proc.returncode}"
                
        except Exception as e:
            return False, None, str(e)
        finally:
            self._proc = None

    def _ytdlp_cmd(
        self, url: str, out_dir: str, platform: str, ctype: str,
        fmt: Optional[str] = None, merge_ext: Optional[str] = None,
        playlist_mode: str = "no", playlist_items: str = "",
        resume_path: Optional[str] = None
    ) -> List[str]:
        fragments = SpeedTuner.get_concurrent_fragments() if CFG.auto_tune_speed else 6
        
        if platform == "facebook":
            template = os.path.join(out_dir, "FB_%(id)s.%(ext)s")
        else:
            template = os.path.join(out_dir, "%(uploader,creator,webpage_url_domain).30s - %(title,id).50s [%(id)s].%(ext)s")

        cmd = [
            "yt-dlp",
            "-N", str(CFG.concurrent),
            "--concurrent-fragments", str(fragments),
            "--no-warnings",
            "--windows-filenames",
            "--user-agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
            "--retries", str(CFG.max_retries),
            "--fragment-retries", str(CFG.max_retries),
            "--socket-timeout", "30",
            "--no-check-certificates",
            "--continue",
            "-o", template,
            "--embed-metadata",
            "--download-archive", os.path.join(TMP_DIR, "archive.txt"),
        ]

        if playlist_mode == "no":
            cmd += ["--no-playlist"]
        else:
            cmd += ["--yes-playlist"]
            if playlist_items:
                cmd += ["--playlist-items", playlist_items]

        if resume_path and os.path.exists(resume_path):
            cmd += ["-o", resume_path]

        if platform == "facebook":
            cmd += ["--add-header", "Referer:https://www.facebook.com/"]
            cmd += ["--add-header", "Accept-Language:en-US,en;q=0.9"]
        else:
            cmd += ["--add-header", "Accept-Language:en-US,en;q=0.9"]

        if platform == "pinterest":
            cmd += ["--extractor-args", "pinterest:quality=original"]
            cmd += ["-f", "best"]
            cf = os.path.join(COOKIES_DIR, "pinterest.txt")
            if os.path.exists(cf):
                cmd += ["--cookies", cf]
        elif platform == "youtube":
            if fmt:
                cmd += ["-f", fmt]
            else:
                cmd += ["-f", "bestvideo[ext=mp4]+bestaudio[ext=m4a]/bestvideo+bestaudio/best"]
        else:
            cmd += ["-f", "bestvideo+bestaudio/best"]
        
        if merge_ext in ("mp3", "m4a", "opus"):
            cmd += ["--extract-audio", "--audio-format", merge_ext, "--audio-quality", "0"]
        elif merge_ext and merge_ext != "mp4":
            cmd += ["--merge-output-format", merge_ext]
        else:
            cmd += ["--merge-output-format", "mp4"]

        if platform == "tiktok" and CFG.tiktok_nowm:
            cmd += ["--extractor-args", "tiktok:no_watermark"]

        if platform == "youtube":
            cmd += ["--extractor-args", "youtube:player_client=android,web"]
            if CFG.yt_subs:
                cmd += ["--write-subs", "--sub-langs", "en,ar"]
            cf = os.path.join(COOKIES_DIR, "youtube.txt")
            if os.path.exists(cf):
                cmd += ["--cookies", cf]

        if platform == "instagram":
            cf = self._get_clean_cookies("instagram")
            if cf and os.path.exists(cf):
                cmd += ["--cookies", cf]
            if CFG.ig_user and CFG.ig_pass:
                cmd += ["--username", CFG.ig_user, "--password", CFG.ig_pass]

        if platform == "facebook":
            cf = os.path.join(COOKIES_DIR, "facebook.txt")
            if os.path.exists(cf):
                cmd += ["--cookies", cf]

        if platform == "vk":
            cf = self._get_clean_cookies("vk")
            if cf and os.path.exists(cf):
                cmd += ["--cookies", cf]
            # FIX: VK يحوّل لـ badbrowser.php بدون هيدرز حقيقية
            cmd += ["--add-header", "Referer:https://vk.com/"]
            cmd += ["--add-header", "Origin:https://vk.com"]
            cmd += ["--extractor-args", "vk:api_token="]
             
        thumb_template = os.path.join(TMP_DIR, "%(id)s.%(ext)s")
        cmd += ["-o", f"thumbnail:{thumb_template}",
                "--write-thumbnail", "--convert-thumbnails", "jpg"]
        if merge_ext in ("mp3", "m4a"):
            cmd += ["--embed-thumbnail"]

        cmd.append(url)
        return cmd

    def _direct_download(self, url: str, dest_dir: str, silent: bool = False) -> Tuple[bool, Optional[str], str]:
        try:
            if not Security.disk_ok(dest_dir, need_mb=10):
                return False, None, "Insufficient disk space"
            name = get_clean_direct_name(url)
            dest = os.path.join(dest_dir, name)
            n = 1
            while os.path.exists(dest):
                stem, ext = os.path.splitext(name)
                dest = os.path.join(dest_dir, f"{stem}_{n}{ext}")
                n += 1
            
            # Only use aria2c for actual direct file URLs (with known extensions)
            if self._aria2c_path and self._is_direct_file_url(url):
                success, final_path, error = self._run_aria2c(url, dest_dir, name, silent=silent)
                if success and final_path:
                    return True, final_path, ""
            
            session = URLResolver._get_session()
            r = session.get(url, headers={"User-Agent": CFG.user_agent}, stream=True, timeout=30, allow_redirects=True)
            r.raise_for_status()
            total = int(r.headers.get("content-length", 0))
            stem = os.path.splitext(name)[0][:22]
            size_label = f"{total/1048576:.1f}MB" if total else "-"
            if not silent:
                Bar.set_meta(name=stem, size=size_label)
            with open(dest, "wb") as f:
                done = 0
                t_start = time.time()
                for chunk in r.iter_content(chunk_size=CFG.chunk_size):
                    if self._cancel.is_set():
                        try:
                            os.remove(dest)
                        except Exception:
                            pass
                        return False, None, "Cancelled"
                    if chunk:
                        f.write(chunk)
                        done += len(chunk)
                        elapsed = time.time() - t_start or 0.001
                        speed = f"{done/elapsed/1048576:.1f}MB/s"
                        pct = done / total * 100 if total else 0.0
                        if not silent:
                            Bar.update(pct, speed=speed)
            if not silent:
                Bar.clear()
            
            # Validate downloaded file
            if not self._is_valid_downloaded_file(dest):
                try:
                    os.remove(dest)
                except Exception:
                    pass
                return False, None, "Downloaded file is invalid (HTML/error page)"
            
            return True, dest, ""
        except Exception as e:
            return False, None, str(e)

    def _vk_audio_download(self, url: str, dest: str, silent: bool = False) -> Tuple[bool, Optional[str], str]:
        """تحميل موسيقى VK باستخدام gallery-dl أو yt-dlp مع معالجة خاصة"""
        # محاولة 1: gallery-dl
        if self._gallery_dl_path:
            cookie_file = self._get_clean_cookies("vk")
            cmd = ["gallery-dl", "-d", dest]
            if cookie_file and os.path.exists(cookie_file):
                cmd += ["--cookies", cookie_file]
            cmd.append(url)
            
            try:
                p = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
                if p.returncode == 0:
                    for line in p.stdout.splitlines():
                        line = line.strip()
                        if line and os.path.exists(line) and os.path.isfile(line):
                            return True, line, ""
            except Exception:
                pass

        # محاولة 2: استخراج رابط الملف المباشر من الصفحة
        try:
            session = URLResolver._get_session()
            headers = {
                "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
                "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                "Accept-Language": "en-US,en;q=0.5",
                "Referer": "https://vk.com/",
            }
            r = session.get(url, headers=headers, cookies=self._vk_cookies_dict(), timeout=30)
            
            # البحث عن رابط MP3 بالصفحة
            mp3_match = re.search(r'(https?://[^"\']+\.mp3[^"\']*)', r.text)
            if mp3_match:
                mp3_url = mp3_match.group(1)
                name = f"VK_{int(time.time())}.mp3"
                return self._direct_download(mp3_url, dest, silent=silent)
                
            # البحث عن رابط M3U8 (HLS stream)
            m3u8_match = re.search(r'(https?://[^"\']+\.m3u8[^"\']*)', r.text)
            if m3u8_match and self._ffmpeg_path:
                m3u8_url = m3u8_match.group(1)
                out_file = os.path.join(dest, f"VK_{int(time.time())}.mp3")
                ff_cmd = [
                    "ffmpeg", "-y", "-headers", f"Referer: https://vk.com/",
                    "-i", m3u8_url, "-c:a", "libmp3lame", "-q:a", "2", out_file
                ]
                p = subprocess.run(ff_cmd, capture_output=True, text=True, timeout=300)
                if p.returncode == 0 and os.path.exists(out_file):
                    return True, out_file, ""
                    
        except Exception as e:
            return False, None, str(e)
            
        return False, None, "VK audio: Could not extract direct URL. Try using VK app or website."

    def _vk_cookies_dict(self) -> Dict[str, str]:
        """تحويل كوكيز VK لـ dict"""
        cookie_file = self._get_clean_cookies("vk")
        if not cookie_file:
            return {}
        cookies = {}
        try:
            with open(cookie_file, "r", encoding="utf-8", errors="ignore") as f:
                for line in f:
                    line = line.strip()
                    if not line or line.startswith("#"):
                        continue
                    parts = line.split("\t")
                    if len(parts) >= 7:
                        name = parts[5]
                        value = parts[6]
                        cookies[name] = value
        except Exception:
            pass
        return cookies

    def _gallerydl(self, url: str, dest: str) -> Tuple[bool, Optional[str], str]:
        if not self._gallery_dl_path:
            return False, None, "gallery-dl not installed"
        
        filename_format = "{category}_{user[name]|user|username|author[username]|author|uploader|board[name]|board|id}.{extension}"
        
        cmd = [
            "gallery-dl",
            "-d", dest,
            "-f", filename_format,
            "-o", "extractor.pinterest.quality=original",
        ]
        
        platform, _ = detect_platform(url)
        cookie_file = self._get_clean_cookies(platform)
        if cookie_file and os.path.exists(cookie_file):
            cmd += ["--cookies", cookie_file]
        
        cmd.append(url)
        
        try:
            p = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
            if p.returncode == 0:
                downloaded_files = []
                for line in p.stdout.splitlines():
                    line_stripped = line.strip()
                    if line_stripped:
                        if os.path.exists(line_stripped) and os.path.isfile(line_stripped):
                            downloaded_files.append(line_stripped)
                        else:
                            resolved_path = os.path.join(dest, os.path.basename(line_stripped))
                            if os.path.exists(resolved_path) and os.path.isfile(resolved_path):
                                downloaded_files.append(resolved_path)
                
                if downloaded_files:
                    return True, downloaded_files[-1], ""
                
                t_before = time.time() - 300
                img_path = self._newest_image_in_dir(dest, t_before)
                return True, img_path or dest, ""
            return False, None, (p.stderr[-300:] if p.stderr else "gallery-dl failed")
        except Exception as e:
            return False, None, str(e)

    def _newest_image_in_dir(self, d: str, before_time: float) -> Optional[str]:
        try:
            files = []
            for ext in (".jpg", ".jpeg", ".webp", ".png", ".gif"):
                pattern = os.path.join(d, "**", f"*{ext}")
                for fp in glob.glob(pattern, recursive=True):
                    if os.path.isfile(fp) and os.path.getctime(fp) > before_time:
                        files.append(fp)
            return max(files, key=os.path.getctime) if files else None
        except Exception:
            return None

    def process(self, url: str, yt_fmt: Optional[str] = None,
                yt_ext: Optional[str] = None, yt_out: Optional[str] = None,
                silent: bool = False, batch_mode: bool = False,
                playlist_mode: str = "no", playlist_items: str = "") -> bool:
        with self._semaphore:
            return self._process_inner(url, yt_fmt, yt_ext, yt_out, silent, batch_mode, playlist_mode, playlist_items)

    def _process_inner(self, url: str, yt_fmt: Optional[str] = None,
                       yt_ext: Optional[str] = None, yt_out: Optional[str] = None,
                       silent: bool = False, batch_mode: bool = False,
                       playlist_mode: str = "no", playlist_items: str = "") -> bool:
        self.reset()
        resolved_url = URLResolver.resolve(url)
        ok, err = Security.validate(resolved_url)
        if not ok:
            if not silent:
                print(f"\n{C.R}[X] Invalid URL: {err}{C.D}")
            return False
        platform, ctype = detect_platform(url)
        dest = yt_out or output_dir(platform, ctype)
        os.makedirs(dest, exist_ok=True)
        if not silent:
            print(f"\n{C.G}[->] {platform.upper()} / {ctype}{C.D}  {C.W}{resolved_url[:80]}{C.D}")
        if not batch_mode:
            Notifier.info("Doom23", f"Starting {platform} download...")
        rid = self.db.add(resolved_url, platform, ctype)
        t0 = time.time()
        success = False
        final_path: Optional[str] = None
        error = ""

        parsed_url = urlparse(resolved_url)
        path_lower = parsed_url.path.lower()
        is_direct_image = any(path_lower.endswith(ext) for ext in (".jpg", ".jpeg", ".png", ".webp", ".gif", ".jfif", ".bmp"))

        if platform == "pinterest":
            if self._yt_dlp_path:
                cmd = self._ytdlp_cmd(resolved_url, dest, platform, ctype, 
                                      fmt="best", merge_ext=None,
                                      playlist_mode=playlist_mode, playlist_items=playlist_items)
                success, error = self._run_ytdlp(cmd, silent=silent)
                if success and self._final_file and os.path.exists(self._final_file):
                    final_path = self._final_file
            
            if not success:
                success, final_path, error = self._gallerydl(resolved_url, dest)
        elif platform == "vk" and ctype == "audio":
            # yt-dlp ما بيدعم audio tracks من VK
            # نستخدم gallery-dl أو نحمل المباشر
            success, final_path, error = self._vk_audio_download(resolved_url, dest, silent=silent)

        elif platform == "instagram" and ctype == "post":
            success, final_path, error = self._gallerydl(resolved_url, dest)
            if not success and self._yt_dlp_path:
                success, error = self._run_ytdlp(
                    self._ytdlp_cmd(resolved_url, dest, platform, ctype, fmt=yt_fmt, merge_ext=yt_ext,
                                      playlist_mode=playlist_mode, playlist_items=playlist_items),
                    silent=silent
                )
                if success and self._final_file:
                    final_path = self._final_file
        
        elif ctype == "image" or is_direct_image:
            success, final_path, error = self._gallerydl(resolved_url, dest)
            if not success:
                success, final_path, error = self._direct_download(resolved_url, dest, silent=silent)
        
        elif not self._yt_dlp_path:
            success, final_path, error = self._direct_download(resolved_url, dest, silent=silent)
        
        else:
            cmd = self._ytdlp_cmd(resolved_url, dest, platform, ctype, fmt=yt_fmt, merge_ext=yt_ext,
                                  playlist_mode=playlist_mode, playlist_items=playlist_items)
            success, error = self._run_ytdlp(cmd, silent=silent)
            if success and self._final_file and os.path.exists(self._final_file):
                final_path = self._final_file

        if not success and platform == "direct" and not is_direct_image:
            success, final_path, error = self._direct_download(resolved_url, dest, silent=silent)

        elapsed = time.time() - t0
        cleanup_temp_files(dest)

        if success and final_path and os.path.exists(final_path) and os.path.isfile(final_path):
            size_mb = os.path.getsize(final_path) / 1048576
            name = os.path.basename(final_path)
            self.db.done(rid, final_path, size_mb)
            if not silent:
                Bar.done_line(name, size_mb, final_path, elapsed)
                print()
            if not batch_mode:
                thumb = extract_thumb(final_path)
                Notifier.done(name, size_mb, final_path, thumb)
                threading.Thread(target=_cleanup_thumb, args=(thumb,), daemon=True).start()
            return True
        else:
            short_err = error.strip().split("\n")[-1][:120] if error and error.strip() else "Unknown error"
            self.db.fail(rid, error)
            if not silent:
                print(f"\n{C.R}[X] Failed: {short_err}{C.D}\n")
            if not batch_mode:
                Notifier.fail(short_err)
            if any(k in error.lower() for k in ["extractor", "unsupported", "sign in", "login", "rate limit", "403", "private"]):
                threading.Thread(
                    target=lambda: subprocess.run(
                        [sys.executable, "-m", "pip", "install", "-q", "-U", "yt-dlp"],
                        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL
                    ), daemon=True
                ).start()
            return False

    def process_batch(self, urls: List[str], silent: bool = False) -> Dict[str, Any]:
        if not urls:
            return {"total": 0, "success": 0, "failed": 0, "size_mb": 0.0}

        workers = SpeedTuner.get_workers() if CFG.auto_tune_speed else CFG.max_concurrent_downloads
        results = {"total": len(urls), "success": 0, "failed": 0, "size_mb": 0.0, "paths": []}

        print(f"\n{C.C}{C.BLD}  BATCH DOWNLOAD{C.D}  {C.W}{len(urls)} URLs | {workers} workers{C.D}\n")

        with ThreadPoolExecutor(max_workers=workers) as executor:
            future_to_url = {
                executor.submit(self.process, url, silent=True, batch_mode=True): url
                for url in urls
            }
            for future in as_completed(future_to_url):
                url = future_to_url[future]
                try:
                    success = future.result()
                    if success:
                        results["success"] += 1
                    else:
                        results["failed"] += 1
                except Exception as e:
                    results["failed"] += 1
                    if not silent:
                        print(f"{C.R}[X] Exception for {url[:50]}: {e}{C.D}")

        total_mb = 0.0
        for row in self.db.history(limit=results["total"]):
            if row.get("size_mb"):
                total_mb += row["size_mb"]
        results["size_mb"] = total_mb

        if not silent:
            print(f"\n{C.G}{C.BLD}  BATCH COMPLETE{C.D}")
            print(f"  {C.G}Success:{C.D} {results['success']}  {C.R}Failed:{C.D} {results['failed']}")
            print(f"  {C.C}Total Size:{C.D} {format_size_mb(total_mb)}{C.D}")
            Notifier.batch_done(results["success"], total_mb)

        return results


# ---------------------------------------------------------------------------
# BANNER
# ---------------------------------------------------------------------------

class Colors:
    W = "\033[97m"
    G = "\033[93m"
    C = "\033[1;96m"
    D = "\033[0m"

def get_banner() -> str:
    width = shutil.get_terminal_size().columns
    BC = Colors()
    box_width = 45
    total_pad = max(0, width - box_width)
    l_pad = " " * (total_pad // 2)

    lines = [
        "",
        f"{l_pad}{BC.C}╭────────────────────────────────────────────╮{BC.D}",
        f"{l_pad}{BC.C}│{BC.D}             🌎 {BC.G}#{BC.D}(JAK)-23{BC.G}#{BC.D} 🌎               {BC.C}│{BC.D}",
        f"{l_pad}{BC.C}│{BC.D}       {BC.W}ULTIMATE MEDIA ⏬DOWNLOADER⬇️  {BC.D}       {BC.C}│{BC.D}",
        f"{l_pad}{BC.C}├────────────────────────────────────────────┤{BC.D}",
        f"{l_pad}{BC.C}│{BC.D}  ⚜️ {BC.G}V:{BC.D} {BC.D}1.0{BC.D}              👽 {BC.G}By:{BC.D} {BC.W}Joseph Ak23{BC.D}  {BC.C}│{BC.D}",
        f"{l_pad}{BC.C}╰────────────────────────────────────────────╯{BC.D}",
        f"{l_pad} 🟢Support:{BC.W}YouTube🔴Facebook🔵Instgram🟡{BC.D}+1800{BC.D}",
        ""
    ]

    return "\n".join(lines)

# ---------------------------------------------------------------------------
# CONTROL PANEL
# ---------------------------------------------------------------------------
class ControlPanel:
    @classmethod
    def show(cls):
        os.system("clear")
        print(get_banner())
        print()
        daemon_active, daemon_pid = cls._get_daemon_status()
        clip_active = CFG.clipboard_mon

        print(f"{C.C}{C.BLD}  CONTROL CENTER{C.D}")
        print()
        print(f"{C.W}{C.BLD}  CLIPBOARD MONITOR{C.D}")
        if clip_active:
            print(f"{C.G}  * Status:   ACTIVE{C.D}")
            print(f"{C.C}  > Mode:     Interactive Loop{C.D}")
            print(f"{C.G}  ! Action:   Auto-detects URLs{C.D}")
        else:
            print(f"{C.R}  * Status:   DISABLED{C.D}")
            print(f"{C.W}  > Mode:     Not monitoring{C.D}")
        print()
        print(f"{C.W}{C.BLD}  BACKGROUND DAEMON{C.D}")
        if daemon_active:
            print(f"{C.G}  * Status:   RUNNING{C.D}")
            print(f"{C.C}  > PID:      {daemon_pid}{C.D}")
            print(f"{C.G}  ! Action:   Auto-DL bg{C.D}")
        else:
            print(f"{C.R}  * Status:   STOPPED{C.D}")
            print(f"{C.W}  > PID:      -{C.D}")
            print(f"{C.W}  ! Action:   No bg service{C.D}")
        print()
        print(f"{C.C}{C.BLD}  CONTROLS{C.D}")
        print()
        if clip_active:
            print(f"{C.R}  [1] STOP  Clipboard Monitor{C.D}")
        else:
            print(f"{C.G}  [1] START Clipboard Monitor{C.D}")
        if daemon_active:
            print(f"{C.R}  [2] STOP  Background Daemon{C.D}")
        else:
            print(f"{C.G}  [2] START Background Daemon{C.D}")
        print()
        print(f"{C.C}  [3] RESTART Both Services{C.D}")
        print(f"{C.G}  [4] STATUS  Detailed Info{C.D}")
        print(f"{C.Y}  [5] SPEED   Test Connection{C.D}")
        print(f"{C.W}  [0] BACK    Return to Main{C.D}")
        print()

        choice = safe_input(f"  {C.C}>{C.D} {C.W}Choose action:{C.D} ").strip()
        if choice == "1":
            CFG.clipboard_mon = not CFG.clipboard_mon
            CFG.save()
            status = "ENABLED" if CFG.clipboard_mon else "DISABLED"
            color = C.G if CFG.clipboard_mon else C.R
            print(f"\n  {color}  Clipboard {status}!{C.D}")
            time.sleep(1)
            cls.show()
        elif choice == "2":
            if daemon_active:
                if cls._stop_daemon(daemon_pid):
                    print(f"\n  {C.G}  Daemon stopped!{C.D}")
                else:
                    print(f"\n  {C.R}  Failed to stop.{C.D}")
            else:
                if cls._start_daemon():
                    print(f"\n  {C.G}  Daemon started!{C.D}")
                else:
                    print(f"\n  {C.R}  Failed to start.{C.D}")
            time.sleep(1.5)
            cls.show()
        elif choice == "3":
            if daemon_active:
                cls._stop_daemon(daemon_pid)
            CFG.clipboard_mon = True
            CFG.save()
            cls._start_daemon()
            print(f"\n  {C.G}  Both services restarted!{C.D}")
            time.sleep(1.5)
            cls.show()
        elif choice == "4":
            cls._show_detailed_status(daemon_active, daemon_pid, clip_active)
        elif choice == "5":
            cls._speed_test()
        elif choice == "0":
            return
        else:
            cls.show()

    @classmethod
    def _speed_test(cls):
        print(f"\n{C.C}{C.BLD}  SPEED TEST{C.D}")
        print(f"  {C.Y}Testing connection...{C.D}")
        mbps = SpeedTuner.test()
        if mbps > 0:
            fragments = SpeedTuner.get_concurrent_fragments()
            workers = SpeedTuner.get_workers()
            print(f"\n  {C.G}Speed: {mbps:.1f} Mbps{C.D}")
            print(f"  {C.C}Optimal Fragments: {fragments}{C.D}")
            print(f"  {C.C}Optimal Workers: {workers}{C.D}")
        else:
            print(f"\n  {C.R}Speed test failed.{C.D}")
        safe_input(f"\n  {C.W}Press Enter...{C.D}")
        cls.show()

    @classmethod
    def _show_detailed_status(cls, daemon_active: bool, daemon_pid: Optional[int], clip_active: bool):
        os.system("clear")
        print(get_banner())
        print()

        print(f"{C.C}{C.BLD}  SYSTEM STATUS REPORT{C.D}")
        print()
        print(f"{C.W}{C.BLD}  CLIPBOARD MONITOR{C.D}")
        st = "ACTIVE" if clip_active else "INACTIVE"
        sc = C.G if clip_active else C.R
        print(f"{C.C}  State:    {sc}{st}{C.D}")
        th = "Running" if clip_active else "Not running"
        tc = C.G if clip_active else C.W
        print(f"{C.W}  Thread:   {tc}{th}{C.D}")
        ad = "Yes" if clip_active else "No"
        ac = C.G if clip_active else C.W
        print(f"{C.W}  Auto-dl:  {ac}{ad}{C.D}")
        print()
        print(f"{C.W}{C.BLD}  BACKGROUND DAEMON{C.D}")
        ds = "RUNNING" if daemon_active else "STOPPED"
        dc = C.G if daemon_active else C.R
        print(f"{C.C}  State:    {dc}{ds}{C.D}")
        dp = daemon_pid if daemon_pid else "-"
        dpc = C.G if daemon_active else C.W
        print(f"{C.W}  PID:      {dpc}{dp}{C.D}")
        db = "Monitored" if daemon_active else "N/A"
        dbc = C.G if daemon_active else C.W
        print(f"{C.W}  Battery:  {dbc}{db}{C.D}")
        print()
        print(f"{C.C}{C.BLD}  DEPENDENCIES{C.D}")
        deps = check_deps()
        for name, ok in deps.items():
            mark = f"{C.G}OK{C.D}" if ok else f"{C.R}MISSING{C.D}"
            print(f"  {mark} {C.W}{name}{C.D}")
        print()
        print(f"{C.C}{C.BLD}  PERFORMANCE{C.D}")
        print(f"  {C.W}URL Cache Hit:{C.D} {C.G}{URLResolver.stats()}{C.D}")
        print(f"  {C.W}Speed:{C.D} {C.G}{SpeedTuner._speed_mbps:.1f} Mbps{C.D}")
        print(f"  {C.W}Battery:{C.D} {C.G}{BatteryManager.get_level()}%{C.D}")
        print()
        safe_input(f"  {C.W}Press Enter...{C.D}")
        cls.show()

    @classmethod
    def _get_daemon_status(cls) -> Tuple[bool, Optional[int]]:
        pid_file = os.path.expanduser("~/.doom23_daemon.pid")
        if not os.path.exists(pid_file):
            return False, None
        try:
            with open(pid_file, "r") as f:
                pid = int(f.read().strip())
            os.kill(pid, 0)
            return True, pid
        except (OSError, ValueError):
            return False, None

    @classmethod
    def _start_daemon(cls) -> bool:
        try:
            script_path = os.path.abspath(__file__)
            subprocess.Popen(
                [sys.executable, script_path, "--daemon"],
                stdout=subprocess.DEVNULL,
                stderr=subprocess.DEVNULL,
                start_new_session=True
            )
            time.sleep(1)
            return cls._get_daemon_status()[0]
        except Exception:
            return False

    @classmethod
    def _stop_daemon(cls, pid: int) -> bool:
        try:
            os.kill(pid, 15)
            time.sleep(0.5)
            pid_file = os.path.expanduser("~/.doom23_daemon.pid")
            if os.path.exists(pid_file):
                os.remove(pid_file)
            return True
        except (OSError, PermissionError):
            return False
        except Exception:
            return False

# ---------------------------------------------------------------------------
# DAEMON MODE BACKGROUND RUNNER (v5.0: Battery-aware + Adaptive)
# ---------------------------------------------------------------------------

def run_background_daemon():
    pid_file = os.path.expanduser("~/.doom23_daemon.pid")
    if os.path.exists(pid_file):
        try:
            with open(pid_file, "r") as f:
                pid = int(f.read().strip())
            os.kill(pid, 0)
            sys.exit(0)
        except (OSError, ValueError):
            pass
    with open(pid_file, "w") as f:
        f.write(str(os.getpid()))

    db = DB(DB_FILE)
    engine = Engine(db)
    clip = Clipboard()
    Notifier.info("Doom Daemon", "Auto clipboard downloader ACTIVE!")

    try:
        while True:
            if BatteryManager.is_low():
                # v5.0: Deep sleep when battery low
                time.sleep(BatteryManager.get_sleep_interval())
                continue

            url = clip.poll()
            if url:
                platform, ctype = detect_platform(url)
                clip.clear()
                if platform == "youtube":
                    Notifier._send(
                        title="YouTube Link Copied",
                        content="Tap to launch Doom and pick format.",
                        led="FF0000",
                        sound=True,
                        buttons=[
                            ("Open Doom", "am start --user 0 -n com.termux/.TermuxActivity")
                        ]
                    )
                else:
                    Notifier.info("Background DL", f"Auto-dl {platform.upper()}...")
                    engine.process(url, silent=True)

            # v5.0: Adaptive sleep based on battery
            time.sleep(BatteryManager.get_clipboard_interval())
    except Exception:
        pass
    finally:
        if os.path.exists(pid_file):
            try:
                os.remove(pid_file)
            except Exception:
                pass

# ---------------------------------------------------------------------------
# SAFE INPUT
# ---------------------------------------------------------------------------

def safe_input(prompt: str = "") -> str:
    try:
        return input(prompt).strip()
    except (EOFError, KeyboardInterrupt):
        return ""

# ---------------------------------------------------------------------------
# HELP SCREEN
# ---------------------------------------------------------------------------

def show_help():
    os.system("clear")
    print(get_banner())
    print()

    print(f"{C.C}{C.BLD}  COMMAND REFERENCE{C.D}")
    print()
    commands = [
        ("h",      "Help",          "Show help"),
        ("clip",   "Control Panel", "Daemon & Clip"),
        ("hist",   "History",       "DL History"),
        ("retry",  "Retry Failed",  "Retry failed"),
        ("clean",  "Clean Cache",   "Clear temp"),
        ("update", "Update Tools",  "Update tools"),
        ("diag",   "Diagnostics",   "Auto-fix"),
        ("config", "Show Config",   "Show config"),
        ("cookies","Cookie Guide",  "Cookie setup"),
        ("dirs",   "Show Folders",  "Show folders"),
        ("batch",  "Batch DL",      "Multi-URL download"),
        ("cl",     "Clear Screen",  "Clear screen"),
        ("c",      "Cancel DL",     "Cancel DL"),
        ("exit",   "Quit",          "Exit app"),
    ]
    for cmd, desc, info in commands:
        print(f"  {C.C}[{cmd:<7}]{C.D} {C.G}{desc:<13}{C.D} {C.W}{info}{C.D}")
    print()
    print(f"{C.G}{C.BLD}  SUPPORTED PLATFORMS{C.D}")
    print(f"  {C.ORG}YouTube{C.D}  {C.PNK}TikTok{C.D}  {C.C}Instagram{C.D}")
    print(f"  {C.Y}Facebook{C.D} {C.G}X{C.D}       {C.G}Snapchat{C.D}")
    print(f"  {C.C}Pinterest{C.D} {C.G}Reddit{C.D}  {C.C}Twitch{C.D} +1800")
    print()

# ---------------------------------------------------------------------------
# MAIN APPLICATION (v5.0: queue.Queue + ThreadPool + Batch)
# ---------------------------------------------------------------------------

class App:
    def _scheduler_loop(self):
        while self._scheduler_active:
            try:
                check_scheduled_downloads(self.db, self.engine)
            except Exception:
                pass
            time.sleep(30)

    def _schedule(self):
        print(f"\n{C.C}{C.BLD}  SCHEDULE DOWNLOAD{C.D}")
        url = safe_input(f"  {C.W}URL: {C.D}").strip()
        if not url.startswith("http"):
            print(f"{C.R}Invalid URL{C.D}")
            return
        delay = safe_input(f"  {C.W}Delay in minutes: {C.D}").strip()
        try:
            minutes = int(delay)
            if minutes < 1:
                print(f"{C.R}Minimum 1 minute{C.D}")
                return
            schedule_download(self.db, url, minutes)
            if not self._scheduler_active:
                self._scheduler_active = True
                self._scheduler_thread = threading.Thread(target=self._scheduler_loop, daemon=True)
                self._scheduler_thread.start()
        except ValueError:
            print(f"{C.R}Invalid number{C.D}")

    def __init__(self):
        self.db = DB(DB_FILE)
        self.engine = Engine(self.db)
        self.clip = Clipboard()
        self.running = True
        # v5.0: Professional queue.Queue instead of deque
        self._dl_q: queue.Queue = queue.Queue()
        # v5.0: ThreadPoolExecutor for background processing
        self._executor = ThreadPoolExecutor(max_workers=2)
        self._futures: List[Any] = []
        # Scheduler
        self._scheduler_active = False
        self._scheduler_thread: Optional[threading.Thread] = None

    def _clip_loop(self):
        if not self.clip._ok:
            return
        pid_file = os.path.expanduser("~/.doom23_daemon.pid")
        while self.running:
            if not CFG.clipboard_mon:
                time.sleep(2)
                continue
            daemon_active = False
            if os.path.exists(pid_file):
                try:
                    with open(pid_file, "r") as f:
                        pid = int(f.read().strip())
                    os.kill(pid, 0)
                    daemon_active = True
                except (OSError, ValueError):
                    pass
            if daemon_active:
                time.sleep(3)
                continue

            url = self.clip.poll()
            if url:
                platform, ctype = detect_platform(url)
                self.clip.clear()
                if platform == "youtube":
                    self._dl_q.put(url)
                    print(f"\n{C.C}[Clipboard] YouTube detected:{C.D}")
                    print(f"  {C.W}{url[:70]}{C.D}")
                    print(f"{C.Y}(queued - press Enter){C.D}\n")
                else:
                    print(f"\n{C.C}[Clipboard] {platform.upper()} - downloading...{C.D}")
                    print(f"  {C.W}{url[:70]}{C.D}\n")
                    # v5.0: Submit to ThreadPool instead of raw Thread
                    future = self._executor.submit(self.engine.process, url)
                    self._futures.append(future)
            # v5.0: Adaptive clipboard polling
            time.sleep(BatteryManager.get_clipboard_interval())

    def _diag(self):
        print(f"\n{C.C}{C.BLD}  DIAGNOSTICS{C.D}")
        print()
        deps = check_deps()
        any_bad = False
        for name, ok in deps.items():
            mark = f"{C.G}OK{C.D}" if ok else f"{C.R}FAIL{C.D}"
            print(f"  {mark}  {C.W}{name}{C.D}")
            if not ok:
                any_bad = True
        try:
            du = shutil.disk_usage("/sdcard/Download")
            free = du.free / 1073741824
            print(f"  {C.C}# {C.W}Storage:{C.D} {free:.1f} GB free{C.D}")
        except Exception:
            pass
        print()
        print(f"{C.Y}  Ensure Termux & API have access!{C.D}")
        if any_bad:
            ans = safe_input(f"\n{C.Y}Auto-install missing? [Y/n]: {C.D}").strip().lower()
            if ans in ("", "y"):
                install_missing_deps(deps)
                print(f"{C.G}Done. Restart doom.{C.D}")
        else:
            print(f"\n{C.G}  All systems operational!{C.D}")

    def _history(self):
        rows = self.db.history(25)
        if not rows:
            print(f"{C.Y}No history yet.{C.D}")
            return
        print(f"\n{C.GLD}{C.BLD}  DOWNLOAD HISTORY{C.D}")
        print()
        for r in rows:
            sc = C.G if r["status"] == "done" else C.R
            nm = (r["filename"] or r["url"] or "?")[:40]
            sz = format_size_mb(r["size_mb"]) if r.get("size_mb") else "-"
            print(f"  {sc}[{r['status'].upper():^7}]{C.D} {C.W}{nm}{C.D} {C.SLV}({sz}){C.D}")
        print()

    def _retry(self):
        failed = self.db.failed_urls()
        if not failed:
            print(f"{C.G}No failed downloads.{C.D}")
            return
        print(f"{C.C}Retrying {len(failed)} failed download(s)...{C.D}")
        for row in failed:
            url = row["url"]
            rid = row["id"]
            retry_count = self.db.increment_retry(rid)
            print(f"{C.Y}  Attempt {retry_count}/3 for {url[:50]}...{C.D}")
            self.engine.process(url)

    def _update(self):
        print(f"{C.C}Updating yt-dlp & gallery-dl...{C.D}")
        subprocess.run([sys.executable, "-m", "pip", "install", "-q", "-U", "yt-dlp", "gallery-dl"], check=False)
        print(f"{C.G}Done!{C.D}")

    def _config(self):
        print(f"\n{C.GLD}{C.BLD}  CURRENT CONFIG{C.D}")
        print()
        for k, v in asdict(CFG).items():
            if k != "ig_pass":
                val = str(v)[:35]
                print(f"  {C.W}{k:<18}{C.D}: {C.C}{val}{C.D}")
        print()
        print(f"{C.Y}Edit: {CONFIG_FILE}{C.D}")

    def _dirs(self):
        mapping = {
            "Music":    CFG.music_dir,
            "Videos":   CFG.videos_dir,
            "Reels":    CFG.reels_dir,
            "Stories":  CFG.stories_dir,
            "Images":   CFG.images_dir,
            "Other":    CFG.download_dir,
        }
        print(f"\n{C.GLD}{C.BLD}  DOWNLOAD FOLDERS{C.D}")
        print()
        for label, path in mapping.items():
            exists = "OK" if os.path.isdir(path) else "NO"
            col = C.G if os.path.isdir(path) else C.R
            print(f"  {col}{exists}{C.D}  {C.W}{label:<8}{C.D} {C.C}{path}{C.D}")
        print()

    def _cookies(self):
        print(f"\n{C.GLD}{C.BLD}  COOKIE SETUP GUIDE{C.D}")
        print()
        print(f"{C.W}  Place cookie files here:{C.D}")
        print(f"{C.C}  {COOKIES_DIR}{C.D}")
        print()
        print(f"{C.W}  instagram.txt{C.D} - private posts")
        print(f"{C.W}  facebook.txt{C.D}  - private videos")
        print(f"{C.W}  youtube.txt{C.D}   - age-restricted")
        print()
        print(f"{C.Y}  How to export:{C.D}")
        print(f"{C.W}  1. Install Get cookies.txt extension{C.D}")
        print(f"{C.W}  2. Log in to the site{C.D}")
        print(f"{C.W}  3. Export -> save as <site>.txt{C.D}")
        print(f"{C.W}  4. Copy to {COOKIES_DIR}/{C.D}")
        print()
        print(f"{C.R}  Never share your cookie files!{C.D}")
        print()

    def _clean(self):
        print(f"{C.Y}[*] Cleaning temp and cache...{C.D}")
        count = cleanup_temp_files(TMP_DIR)
        for d in [CFG.download_dir, CFG.videos_dir, CFG.music_dir, CFG.images_dir]:
            count += cleanup_temp_files(d)
        # v5.0: Clear LRU caches
        detect_platform.cache_clear()
        URLResolver.resolve.cache_clear()
        print(f"{C.G}  Done! Removed {count} temp files.{C.D}")
        print(f"{C.C}  Caches cleared.{C.D}")

    def _batch(self):
        print(f"\n{C.C}{C.BLD}  BATCH DOWNLOAD MODE{C.D}\n")
        print(f"  {C.W}Enter URLs (one per line, empty line to start):{C.D}\n")
        urls = []
        while True:
            line = safe_input(f"  {C.C}URL {len(urls)+1}:{C.D} ").strip()
            if not line:
                break
            if line.startswith("http"):
                ok, msg = Security.validate(line)
                if ok:
                    urls.append(line)
                else:
                    print(f"  {C.R}Invalid: {msg}{C.D}")
            else:
                print(f"  {C.R}Must start with http:// or https://{C.D}")

        if not urls:
            print(f"{C.Y}No URLs entered.{C.D}")
            return

        print(f"\n{C.C}Fetching info for {len(urls)} URLs...{C.D}")
        for url in urls:
            try:
                info = get_video_info(url)
                if info:
                    title = info.get("title", "Unknown")[:40]
                    duration = format_duration(info.get("duration", 0))
                    print(f"  {C.G}✓{C.D} {C.W}{title}{C.D} {C.C}({duration}){C.D}")
                else:
                    print(f"  {C.Y}?{C.D} {C.W}{url[:50]}{C.D}")
            except Exception:
                print(f"  {C.Y}?{C.D} {C.W}{url[:50]}{C.D}")

        confirm = safe_input(f"\n{C.W}Start batch? [Y/n]: {C.D}").strip().lower()
        if confirm not in ("", "y"):
            print(f"{C.Y}Cancelled.{C.D}")
            return

        self.engine.process_batch(urls, silent=False)        

    def _handle_url(self, url: str):
        platform, ctype = detect_platform(url)
        yt_fmt = yt_ext = yt_out = None
        playlist_mode = "no"
        playlist_items = ""

        if platform == "youtube":
            if "list=" in url or "playlist" in url:
                mode, items, audio_ext, audio_fmt = playlist_menu(url)
                if mode == "cancel":
                    return
                playlist_mode = mode
                playlist_items = items
                if audio_ext:
                    yt_ext = audio_ext
                if audio_fmt:
                    yt_fmt = audio_fmt
            else:
                # Restored the fast, classic static menu (1-12) for single videos!
                yt_fmt, yt_ext, yt_out = youtube_menu(url)

        self.engine.process(url, yt_fmt=yt_fmt, yt_ext=yt_ext, yt_out=yt_out,
                           playlist_mode=playlist_mode, playlist_items=playlist_items)

    def run(self):
        os.system("clear")

        print(get_banner())
        setup_environment()

        # v5.0: Auto speed test on startup (non-blocking)
        if CFG.auto_tune_speed:
            self._executor.submit(SpeedTuner.test)

        deps = check_deps()
        missing = [k for k, v in deps.items() if not v]
        if missing:
            print(f"{C.Y}[!] Missing: {', '.join(missing)} - type 'diag'{C.D}\n")
        else:
            print(f"{C.W}[✅] All dependencies{C.D} {C.G}OK{C.D}\n")

        clip_t = threading.Thread(target=self._clip_loop, daemon=True)
        clip_t.start()

        # Start scheduler
        self._scheduler_active = True
        self._scheduler_thread = threading.Thread(target=self._scheduler_loop, daemon=True)
        self._scheduler_thread.start()

        print(f"{C.G}Paste URL to download, or 'h' for help.{C.D}")
        print(f"{C.W}Quick: {C.C}doom{C.D} | Panel: {C.C}clip{C.D} | Batch: {C.C}batch{C.D}\n")

        while self.running:
            # v5.0: Process queue safely with queue.Queue
            try:
                while not self._dl_q.empty():
                    u = self._dl_q.get_nowait()
                    platform, _ = detect_platform(u)
                    if platform == "youtube":
                        print(f"\n{C.G}[YouTube from clipboard]{C.D}  {C.W}{u[:70]}{C.D}")
                        self._handle_url(u)
                    self._dl_q.task_done()
            except queue.Empty:
                pass

            # v5.0: Clean up completed futures
            self._futures = [f for f in self._futures if not f.done()]

            try:
                raw = safe_input(f"{C.G}>{C.D} {C.C}JAK23{C.D} {C.G}>{C.D} ")
            except KeyboardInterrupt:
                print(f"\n{C.Y}Use 'exit' or 'c' to cancel.{C.D}")
                continue
            inp = raw.strip()
            if not inp:
                continue
            low = inp.lower()
            if low in ("exit", "quit", "q", "bye"):
                self.running = False
                print(f"{C.Y}Goodbye!👋{C.D}")
                break
            elif low == "h":
                show_help()
            elif low == "hist":
                self._history()
            elif low == "retry":
                self._retry()
            elif low in ("daemon", "clip"):
                ControlPanel.show()
                os.system("clear")
                print(get_banner())
            elif low == "clean":
                self._clean()
            elif low == "update":
                self._update()
            elif low == "diag":
                self._diag()
            elif low == "config":
                self._config()
            elif low == "dirs":
                self._dirs()
            elif low == "cookies":
                self._cookies()
            elif low == "batch":
                self._batch()
            elif low == "cl":
                os.system("clear")
                print(get_banner())
            elif low == "c":
                self.engine.cancel()
                print(f"{C.Y}[X] Cancelled.{C.D}")
            elif inp.startswith("http"):
                ok, msg = Security.validate(inp)
                if ok:
                    self._handle_url(inp)
                else:
                    print(f"{C.R}[!] Invalid URL: {msg}{C.D}")
            else:
                print(f"{C.Y}Unknown '{inp}' - type 'h' for help{C.D}")

        # v5.0: Graceful shutdown
        self._scheduler_active = False
        self._executor.shutdown(wait=False)
# ---------------------------------------------------------------------------
# ENTRY
# ---------------------------------------------------------------------------

if __name__ == "__main__":
    if len(sys.argv) > 1:
        arg = sys.argv[1]
        if arg == "--daemon":
            run_background_daemon()
            sys.exit(0)
        elif arg.startswith("http"):
            setup_environment()
            db = DB(DB_FILE)
            engine = Engine(db)
            engine.process(arg)
            sys.exit(0)
    try:
        App().run()
    except KeyboardInterrupt:
        print(f"\n\n{C.G}[!] Script stopped forcefully via (Ctrl+c)... See you later! 👽{C.D}")
        sys.exit(0)
    except Exception as e:
        print(f"\n{C.R}Fatal: {e}{C.D}")
        sys.exit(1)
