"""
WorkTrack desktop agent (Windows / macOS / Linux).

What it does while the employee is clocked in ("Start work" in the tray menu):
  * takes a screenshot at a random moment inside each block of the hour
    (blocks = 60 / screenshots_per_hour minutes, set by management)
  * counts keyboard and mouse events per minute (counts only — never which keys)
  * marks minutes as idle after N minutes with no input
  * optionally records the name of the app in focus (e.g. "chrome.exe")
  * uploads everything to your WorkTrack server; queues on disk while offline

A tray icon is always visible (green = tracking, grey = paused).

Run from source:  python worktrack_agent.py
Build an .exe:    see BUILD.md
"""
from __future__ import annotations

import io
import json
import logging
import os
import platform
import random
import socket
import subprocess
import sys
import threading
import time
import uuid
from collections import Counter, deque
from datetime import datetime, timezone
from pathlib import Path

import requests
from PIL import Image, ImageDraw, ImageFilter

APP = "WorkTrack"
VERSION = "1.0.0"
SYSTEM = platform.system()  # 'Windows' | 'Darwin' | 'Linux'


# ----------------------------------------------------------------- paths
def config_dir() -> Path:
    if SYSTEM == "Windows":
        base = Path(os.environ.get("APPDATA", Path.home()))
        d = base / APP
    elif SYSTEM == "Darwin":
        d = Path.home() / "Library" / "Application Support" / APP
    else:
        d = Path(os.environ.get("XDG_CONFIG_HOME", Path.home() / ".config")) / "worktrack"
    d.mkdir(parents=True, exist_ok=True)
    return d


CFG_DIR = config_dir()
CFG_FILE = CFG_DIR / "config.json"
QUEUE_DIR = CFG_DIR / "queue"
QUEUE_DIR.mkdir(exist_ok=True)
PENDING_FILE = CFG_DIR / "pending_activity.json"
MAX_QUEUED_SHOTS = 600

logging.basicConfig(filename=CFG_DIR / "agent.log", level=logging.INFO,
                    format="%(asctime)s %(levelname)s %(message)s")
log = logging.getLogger("worktrack")


def app_dir() -> Path:
    return Path(sys.executable).parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent


# Your company's WorkTrack API address, built into the app so employees never type it.
DEFAULT_SERVER_URL = "https://worktrack-api.buyanyinsurance.workers.dev"


def bundled_defaults() -> dict:
    """Optional agent_settings.json (next to the app or in the config folder) overrides the defaults."""
    out = {"server_url": DEFAULT_SERVER_URL}
    for p in (app_dir() / "agent_settings.json", CFG_DIR / "agent_settings.json"):
        if p.exists():
            try:
                out.update(json.loads(p.read_text()))
                break
            except Exception:
                pass
    return out


def load_cfg() -> dict:
    try:
        return json.loads(CFG_FILE.read_text())
    except Exception:
        return {}


def save_cfg(cfg: dict):
    CFG_FILE.write_text(json.dumps(cfg, indent=2))
    try:
        os.chmod(CFG_FILE, 0o600)
    except OSError:
        pass


def iso(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


NOTICE = (
    "This computer runs WorkTrack, your employer's time-tracking tool.\n\n"
    "Only while you are clocked in (tray icon is green), it records:\n"
    "  • screenshots of your screen(s) at random times, several per hour\n"
    "  • how many keyboard and mouse events happen each minute\n"
    "    (counts only — it never records what you type)\n"
    "  • the name of the app in focus (if enabled by your employer)\n\n"
    "When you are clocked out (grey icon) nothing is recorded.\n"
    "Clock out before personal activity, e.g. banking or private messages.\n"
    "Data is sent to your employer's private storage and seen only by management."
)


# ----------------------------------------------------------------- server API
class AuthError(Exception):
    pass


class Api:
    def __init__(self, server: str, token: str | None = None):
        self.server = server.rstrip("/")
        self.token = token
        self.s = requests.Session()
        self.s.headers["User-Agent"] = f"WorkTrackAgent/{VERSION}"

    def _h(self):
        return {"Authorization": f"Bearer {self.token}"}

    def _check(self, r: requests.Response):
        if r.status_code == 401:
            raise AuthError(r.text)
        r.raise_for_status()
        return r.json()

    def enroll(self, code):
        r = self.s.post(f"{self.server}/api/agent/enroll", timeout=20,
                        json={"code": code, "device": f"{socket.gethostname()} ({SYSTEM})"})
        if r.status_code in (401, 429):
            raise AuthError(r.json().get("detail", "sign-in failed"))
        r.raise_for_status()
        return r.json()

    def config(self):
        return self._check(self.s.get(f"{self.server}/api/agent/config", headers=self._h(), timeout=20))

    def start(self):
        return self._check(self.s.post(f"{self.server}/api/agent/session/start", headers=self._h(), timeout=20))

    def stop(self, session_id):
        return self._check(self.s.post(f"{self.server}/api/agent/session/stop", headers=self._h(),
                                       json={"session_id": session_id}, timeout=20))

    def activity(self, session_id, minutes):
        return self._check(self.s.post(f"{self.server}/api/agent/activity", headers=self._h(),
                                       json={"session_id": session_id, "minutes": minutes}, timeout=30))

    def screenshot(self, jpg: Path, thumb: Path, meta: dict):
        with open(jpg, "rb") as f, open(thumb, "rb") as t:
            data = {k: str(v) for k, v in meta.items() if v is not None}
            return self._check(self.s.post(f"{self.server}/api/agent/screenshot", headers=self._h(),
                                           files={"file": ("shot.jpg", f, "image/jpeg"),
                                                  "thumb": ("thumb.jpg", t, "image/jpeg")},
                                           data=data, timeout=60))


# ----------------------------------------------------------------- input counting
class InputMonitor:
    """Counts input events. Never stores which key was pressed."""

    def __init__(self):
        self.lock = threading.Lock()
        self.keys = 0
        self.mouse = 0
        self.active_seconds: set[int] = set()
        self.last_input = time.time()
        self._last_move = 0.0
        self.listeners = []

    def _hit(self, kind):
        now = time.time()
        with self.lock:
            if kind == "k":
                self.keys += 1
            elif kind == "m":
                self.mouse += 1
            self.active_seconds.add(int(now))
            self.last_input = now

    def _move(self, *_):
        now = time.time()
        if now - self._last_move >= 0.25:  # throttle mouse-move storms
            self._last_move = now
            self._hit("m")

    def start(self):
        try:
            from pynput import keyboard, mouse
            kl = keyboard.Listener(on_press=lambda *_: self._hit("k"))
            ml = mouse.Listener(on_move=self._move,
                                on_click=lambda *a: self._hit("m") if len(a) > 3 and a[3] else None,
                                on_scroll=lambda *_: self._hit("m"))
            kl.daemon = ml.daemon = True
            kl.start()
            ml.start()
            self.listeners = [kl, ml]
        except Exception as e:  # e.g. missing permissions on macOS / Wayland
            log.warning("input monitor unavailable: %s", e)

    def take(self, minute_start: float):
        with self.lock:
            k, m = self.keys, self.mouse
            secs = sum(1 for s in self.active_seconds if minute_start <= s < minute_start + 60)
            self.keys = self.mouse = 0
            self.active_seconds = {s for s in self.active_seconds if s >= minute_start + 60}
        return k, m, min(60, secs)

    def reset_idle(self):
        with self.lock:
            self.last_input = time.time()


# ----------------------------------------------------------------- foreground app
def foreground_app() -> str | None:
    try:
        if SYSTEM == "Windows":
            import ctypes
            from ctypes import wintypes
            user32, kernel32 = ctypes.windll.user32, ctypes.windll.kernel32
            hwnd = user32.GetForegroundWindow()
            pid = wintypes.DWORD()
            user32.GetWindowThreadProcessId(hwnd, ctypes.byref(pid))
            h = kernel32.OpenProcess(0x1000, False, pid.value)  # PROCESS_QUERY_LIMITED_INFORMATION
            if not h:
                return None
            try:
                buf = ctypes.create_unicode_buffer(1024)
                size = wintypes.DWORD(1024)
                if kernel32.QueryFullProcessImageNameW(h, 0, buf, ctypes.byref(size)):
                    return os.path.basename(buf.value)
            finally:
                kernel32.CloseHandle(h)
        elif SYSTEM == "Darwin":
            from AppKit import NSWorkspace  # installed with pystray's pyobjc dependency
            a = NSWorkspace.sharedWorkspace().frontmostApplication()
            return str(a.localizedName()) if a else None
        else:
            pid = subprocess.run(["xdotool", "getactivewindow", "getwindowpid"],
                                 capture_output=True, text=True, timeout=2).stdout.strip()
            if pid:
                return Path(f"/proc/{pid}/comm").read_text().strip()
    except Exception:
        return None
    return None


# ----------------------------------------------------------------- screenshots
def grab_screen() -> Image.Image:
    import mss
    with mss.mss() as sct:
        mon = sct.monitors[0]  # virtual screen = all monitors together
        raw = sct.grab(mon)
        return Image.frombytes("RGB", raw.size, raw.bgra, "raw", "BGRX")


def capture_jpeg(blur: bool) -> tuple[bytes, bytes, int, int]:
    """Returns (full JPEG, thumbnail JPEG, width, height)."""
    img = grab_screen()
    img.thumbnail((2560, 1440))
    if blur:
        img = img.filter(ImageFilter.GaussianBlur(8))
    buf = io.BytesIO()
    img.save(buf, "JPEG", quality=60, optimize=True)
    th = img.copy()
    th.thumbnail((480, 300))
    tbuf = io.BytesIO()
    th.save(tbuf, "JPEG", quality=70)
    return buf.getvalue(), tbuf.getvalue(), img.width, img.height


def next_shot_time(now: float, per_hour: int) -> float | None:
    """Random moment inside the next not-yet-passed block of the hour."""
    if per_hour <= 0:
        return None
    block = 3600 / per_hour
    hour_start = now - (now % 3600)
    idx = int((now - hour_start) // block)
    while True:
        b_start = hour_start + idx * block
        t = b_start + random.uniform(5, block - 5)
        if t > now + 2:
            return t
        idx += 1


# ----------------------------------------------------------------- tracker core
class Tracker:
    def __init__(self, api: Api, cfg: dict, server_config: dict):
        self.api = api
        self.cfg = cfg
        self.conf = server_config
        self.monitor = InputMonitor()
        self.tracking = False
        self.session_id: int | None = None
        self.running = True
        self.signed_out = False
        self.next_shot: float | None = None
        self.app_samples: Counter = Counter()
        self.recent_active: deque = deque(maxlen=30)
        self.today_minutes = 0
        self.today = datetime.now().date()
        self.last_shot_label = "-"
        self.pending: list[dict] = self._load_pending()
        self.lock = threading.Lock()
        self.on_change = lambda: None

    def _notify(self):
        try:
            self.on_change()
        except Exception as e:  # a UI glitch must never stop tracking
            log.warning("tray update failed: %s", e)

    # --- persistence of unsent activity
    def _load_pending(self):
        try:
            return json.loads(PENDING_FILE.read_text())
        except Exception:
            return []

    def _save_pending(self):
        PENDING_FILE.write_text(json.dumps(self.pending[-5000:]))

    # --- clock in / out
    def start_work(self):
        if self.tracking or self.signed_out:
            return
        try:
            r = self.api.start()
            self.session_id = r["session_id"]
            self.conf = r.get("config", self.conf)
        except AuthError:
            return self._signed_out()
        except Exception as e:
            log.warning("start offline: %s", e)
            self.session_id = None
        self.monitor.reset_idle()
        self.tracking = True
        self.next_shot = next_shot_time(time.time(), self.conf.get("screenshots_per_hour", 6))
        log.info("clocked in, session %s", self.session_id)
        self._notify()

    def stop_work(self):
        if not self.tracking:
            return
        self.tracking = False
        self.next_shot = None
        self.flush()
        try:
            if self.session_id:
                self.api.stop(self.session_id)
        except Exception as e:
            log.warning("stop failed: %s", e)
        log.info("clocked out")
        self._notify()

    def _signed_out(self):
        log.warning("token rejected by server — signing out")
        self.tracking = False
        self.signed_out = True
        self.cfg.pop("token", None)
        save_cfg(self.cfg)
        self._notify()

    # --- main loop
    def run(self):
        self.monitor.start()
        if bundled_defaults().get("auto_start_tracking") or self.cfg.get("auto_start_tracking"):
            self.start_work()
        cur_minute = int(time.time() // 60)
        last_cfg = time.time()
        last_sample = 0.0
        while self.running:
            time.sleep(1)
            try:
                cur_minute, last_cfg, last_sample = self._tick(cur_minute, last_cfg, last_sample)
            except Exception:
                log.exception("tick failed")

    def _tick(self, cur_minute, last_cfg, last_sample):
        now = time.time()
        if self.tracking and self.conf.get("track_apps") and now - last_sample >= 5:
            last_sample = now
            a = foreground_app()
            if a:
                self.app_samples[a] += 1
        m = int(now // 60)
        if m != cur_minute:
            self._close_minute(cur_minute * 60)
            cur_minute = m
            if m % 5 == 0:  # send activity in 5-minute batches to stay within free limits
                if self.pending:
                    self.flush()
                self.upload_queue()
        if self.tracking and self.next_shot and now >= self.next_shot:
            self.take_screenshot()
            self.next_shot = next_shot_time(now, self.conf.get("screenshots_per_hour", 6))
        if now - last_cfg > 1800 and not self.tracking:
            last_cfg = now
            self.refresh_config()
        return cur_minute, last_cfg, last_sample

    def _close_minute(self, minute_start: float):
        k, mo, secs = self.monitor.take(minute_start)
        if not self.tracking:
            self.app_samples.clear()
            return
        idle_for = time.time() - self.monitor.last_input
        idle = idle_for >= self.conf.get("idle_minutes", 5) * 60
        app = self.app_samples.most_common(1)[0][0] if self.app_samples else None
        self.app_samples.clear()
        rec = {"minute": iso(datetime.fromtimestamp(minute_start, timezone.utc)), "keys": k, "mouse": mo,
               "active_secs": 0 if idle else secs, "idle": idle, "app": app}
        with self.lock:
            self.pending.append(rec)
            self._save_pending()
        self.recent_active.append(0 if idle else secs)
        if datetime.now().date() != self.today:
            self.today, self.today_minutes = datetime.now().date(), 0
        if not idle:
            self.today_minutes += 1
        self._notify()

    def activity_pct(self) -> int:
        per_hour = max(1, self.conf.get("screenshots_per_hour", 6))
        n = max(1, int(60 / per_hour))
        vals = list(self.recent_active)[-n:]
        return round(100 * sum(vals) / (60 * len(vals))) if vals else 0

    def flush(self):
        while True:
            with self.lock:
                batch = list(self.pending[:240])
            if not batch:
                return
            try:
                r = self.api.activity(self.session_id, batch)
                self.conf = r.get("config", self.conf)
                with self.lock:
                    self.pending = self.pending[len(batch):]
                    self._save_pending()
            except AuthError:
                return self._signed_out()
            except Exception as e:
                log.info("activity upload deferred: %s", e)
                return

    def take_screenshot(self):
        try:
            data, thumb, w, h = capture_jpeg(self.conf.get("blur_screenshots", False))
        except Exception as e:
            log.error("screenshot failed: %s", e)
            return
        name = f"{int(time.time())}_{uuid.uuid4().hex[:8]}"
        meta = {"taken_at": iso(datetime.now(timezone.utc)), "session_id": self.session_id,
                "activity_pct": self.activity_pct(),
                "app_name": foreground_app() if self.conf.get("track_apps") else None}
        shots = sorted(QUEUE_DIR.glob("*.jpg"))
        for old in shots[: max(0, len(shots) - MAX_QUEUED_SHOTS + 1)]:
            old.unlink(missing_ok=True)
            old.with_suffix(".json").unlink(missing_ok=True)
            old.with_suffix(".thumb").unlink(missing_ok=True)
        (QUEUE_DIR / f"{name}.thumb").write_bytes(thumb)
        (QUEUE_DIR / f"{name}.json").write_text(json.dumps(meta))
        (QUEUE_DIR / f"{name}.jpg").write_bytes(data)
        self.last_shot_label = datetime.now().strftime("%H:%M")
        log.info("screenshot %s (%dx%d, %d KB)", name, w, h, len(data) // 1024)
        self.upload_queue()
        self._notify()

    def upload_queue(self):
        for jpg in sorted(QUEUE_DIR.glob("*.jpg")):
            meta_f, thumb_f = jpg.with_suffix(".json"), jpg.with_suffix(".thumb")
            try:
                meta = json.loads(meta_f.read_text())
                self.api.screenshot(jpg, thumb_f, meta)
            except AuthError:
                return self._signed_out()
            except FileNotFoundError:
                pass
            except Exception as e:
                log.info("screenshot upload deferred: %s", e)
                return
            jpg.unlink(missing_ok=True)
            meta_f.unlink(missing_ok=True)
            thumb_f.unlink(missing_ok=True)

    def refresh_config(self):
        try:
            self.conf = self.api.config()
        except AuthError:
            self._signed_out()
        except Exception:
            pass

    def status_text(self) -> str:
        if self.signed_out:
            return "Signed out - reopen WorkTrack to sign in"
        h, m = divmod(self.today_minutes, 60)
        state = "Tracking" if self.tracking else "Paused (not recording)"
        return f"{state} · today {h}h {m:02d}m"


# ----------------------------------------------------------------- dialogs (tkinter)
def show_notice(require_accept: bool) -> bool:
    import tkinter as tk
    from tkinter import ttk
    accepted = {"v": False}
    root = tk.Tk()
    root.title(f"{APP} - what is recorded")
    root.resizable(False, False)
    frm = ttk.Frame(root, padding=18)
    frm.pack()
    ttk.Label(frm, text=NOTICE, justify="left", wraplength=460).pack(anchor="w")

    def ok():
        accepted["v"] = True
        root.destroy()

    btns = ttk.Frame(frm)
    btns.pack(fill="x", pady=(14, 0))
    ttk.Button(btns, text="I understand" if require_accept else "Close", command=ok).pack(side="right")
    if require_accept:
        ttk.Button(btns, text="Cancel", command=root.destroy).pack(side="right", padx=6)
    root.attributes("-topmost", True)
    root.mainloop()
    return accepted["v"]


def login_dialog(server_default: str) -> dict | None:
    """First-run sign-in with the one-time code the manager gave the employee."""
    import tkinter as tk
    from tkinter import ttk
    result: dict = {}
    root = tk.Tk()
    root.title(f"{APP} - sign in")
    root.resizable(False, False)
    frm = ttk.Frame(root, padding=18)
    frm.pack()
    server, code, err = tk.StringVar(value=server_default), tk.StringVar(), tk.StringVar()
    row = 0
    ttk.Label(frm, text="Enter the sign-in code your manager sent you.", wraplength=380).grid(
        row=row, column=0, columnspan=2, sticky="w", pady=(0, 8))
    row += 1
    if not server_default:
        ttk.Label(frm, text="Server address").grid(row=row, column=0, sticky="w")
        ttk.Entry(frm, textvariable=server, width=36).grid(row=row, column=1, pady=3)
        row += 1
    ttk.Label(frm, text="Sign-in code").grid(row=row, column=0, sticky="w")
    e1 = ttk.Entry(frm, textvariable=code, width=36)
    e1.grid(row=row, column=1, pady=3)
    row += 1
    ttk.Label(frm, textvariable=err, foreground="#c53030", wraplength=380).grid(row=row, column=0, columnspan=2)
    row += 1

    def submit(*_):
        url = server.get().strip().rstrip("/")
        if url and not url.startswith("http"):
            url = "https://" + url
        try:
            r = Api(url).enroll(code.get().strip())
        except AuthError as e:
            err.set(str(e))
            return
        except Exception as e:
            err.set(f"Cannot reach server: {e.__class__.__name__}")
            return
        result.update(server=url, token=r["token"], name=r["name"], config=r["config"])
        root.destroy()

    ttk.Button(frm, text="Sign in", command=submit).grid(row=row, column=1, sticky="e", pady=(8, 0))
    root.bind("<Return>", submit)
    e1.focus_set()
    root.attributes("-topmost", True)
    root.mainloop()
    return result or None


# ----------------------------------------------------------------- autostart
def enable_autostart():
    exe = sys.executable if getattr(sys, "frozen", False) else f'"{sys.executable}" "{Path(__file__).resolve()}"'
    try:
        if SYSTEM == "Windows":
            import winreg
            k = winreg.OpenKey(winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Run",
                               0, winreg.KEY_SET_VALUE)
            winreg.SetValueEx(k, APP, 0, winreg.REG_SZ, exe if not getattr(sys, "frozen", False) else f'"{exe}"')
            winreg.CloseKey(k)
        elif SYSTEM == "Darwin":
            la = Path.home() / "Library" / "LaunchAgents"
            la.mkdir(parents=True, exist_ok=True)
            args = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, str(Path(__file__).resolve())]
            items = "".join(f"<string>{a}</string>" for a in args)
            (la / "com.worktrack.agent.plist").write_text(
                '<?xml version="1.0" encoding="UTF-8"?><!DOCTYPE plist PUBLIC "-//Apple//DTD PLIST 1.0//EN" '
                '"http://www.apple.com/DTDs/PropertyList-1.0.dtd"><plist version="1.0"><dict>'
                f"<key>Label</key><string>com.worktrack.agent</string><key>ProgramArguments</key><array>{items}</array>"
                "<key>RunAtLoad</key><true/></dict></plist>")
        else:
            d = Path.home() / ".config" / "autostart"
            d.mkdir(parents=True, exist_ok=True)
            (d / "worktrack.desktop").write_text(f"[Desktop Entry]\nType=Application\nName={APP}\nExec={exe}\n")
    except Exception as e:
        log.warning("autostart setup failed: %s", e)


# ----------------------------------------------------------------- tray
def make_icon(color: str) -> Image.Image:
    img = Image.new("RGBA", (64, 64), (0, 0, 0, 0))
    d = ImageDraw.Draw(img)
    d.ellipse((4, 4, 60, 60), fill=color)
    d.line((32, 32, 32, 14), fill="white", width=6)  # clock hands
    d.line((32, 32, 46, 38), fill="white", width=6)
    return img


def run_tray(tracker: Tracker, user_name: str):
    import pystray
    from pystray import Menu, MenuItem as Item

    green, grey = make_icon("#1a8a4a"), make_icon("#8a94a3")
    icon = pystray.Icon(APP, grey, f"{APP}")

    def refresh():
        icon.icon = green if tracker.tracking else grey
        icon.title = f"{APP} - {tracker.status_text()}"
        icon.update_menu()

    tracker.on_change = refresh

    def open_notice(*_):
        exe = [sys.executable] if getattr(sys, "frozen", False) else [sys.executable, str(Path(__file__).resolve())]
        subprocess.Popen(exe + ["--notice"])

    def sign_out(*_):
        tracker.stop_work()
        cfg = load_cfg()
        cfg.pop("token", None)
        save_cfg(cfg)
        quit_app()

    def quit_app(*_):
        tracker.stop_work()
        tracker.running = False
        icon.stop()

    icon.menu = Menu(
        Item(lambda _: f"{user_name}: {tracker.status_text()}", None, enabled=False),
        Item(lambda _: f"Last screenshot: {tracker.last_shot_label}", None, enabled=False),
        Menu.SEPARATOR,
        Item("Start work", lambda *_: threading.Thread(target=tracker.start_work, daemon=True).start(),
             visible=lambda _: not tracker.tracking and not tracker.signed_out, default=True),
        Item("Stop work", lambda *_: threading.Thread(target=tracker.stop_work, daemon=True).start(),
             visible=lambda _: tracker.tracking),
        Menu.SEPARATOR,
        Item("What is recorded?", open_notice),
        Item("Sign out", sign_out),
        Item("Quit (stops tracking)", quit_app),
    )
    threading.Thread(target=tracker.run, daemon=True).start()
    refresh()
    icon.run()


# ----------------------------------------------------------------- main
def single_instance() -> socket.socket | None:
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    try:
        s.bind(("127.0.0.1", 47613))
        s.listen(1)
        return s
    except OSError:
        return None


def main():
    if "--notice" in sys.argv:
        show_notice(require_accept=False)
        return
    lock = single_instance()
    if not lock:
        return  # already running
    cfg = load_cfg()
    defaults = bundled_defaults()

    if not cfg.get("consent_accepted_at"):
        if not show_notice(require_accept=True):
            return
        cfg["consent_accepted_at"] = iso(datetime.now(timezone.utc))
        save_cfg(cfg)

    server_conf = None
    if cfg.get("token") and cfg.get("server"):
        try:
            server_conf = Api(cfg["server"], cfg["token"]).config()
        except AuthError:
            cfg.pop("token", None)
        except Exception:
            server_conf = cfg.get("last_config", {"screenshots_per_hour": 6, "idle_minutes": 5})
    if not cfg.get("token"):
        res = login_dialog(defaults.get("server_url", cfg.get("server", "")))
        if not res:
            return
        cfg.update(server=res["server"], token=res["token"], name=res["name"])
        server_conf = res["config"]
        enable_autostart()
    cfg["last_config"] = server_conf
    save_cfg(cfg)

    tracker = Tracker(Api(cfg["server"], cfg["token"]), cfg, server_conf)
    run_tray(tracker, cfg.get("name", ""))


if __name__ == "__main__":
    main()
