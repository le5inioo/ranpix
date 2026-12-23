#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""RanPix - fnOS native random image API.

Zero third-party dependencies: Python standard library only.
Every first-level subdirectory of the image root becomes one API endpoint.

Two access paths are served by the same process:
  * direct TCP   http://<nas-ip>:<port>/          (configurable port, LAN / API use)
  * fnOS gateway https://<nas-host>/app/ranpix/  (same-origin reverse proxy,
    used by the desktop icon and the mobile app; independent of the TCP port)

The gateway talks to a Unix socket in the app root; fnOS forwards requests
with the /app/ranpix prefix intact, so the handler strips it and injects the
same prefix into every link produced by the management page.
Port and image root are configurable via the install wizard, the app settings
page, or the built-in management page (stored in TRIM_PKGETC/config.json).
"""

import hashlib
import html
import http.client
import ipaddress
import json
import os
import queue
import random
import re
import shutil
import socket
import socketserver
import ssl
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from string import Template
from urllib.parse import parse_qs, quote, unquote, urlencode, urlparse

APPNAME = "ranpix"
APP_TITLE = "RanPix"
VERSION = "2.4.4"
DEFAULT_PORT = 18580
GATEWAY_PREFIX = "/app/ranpix"
SOCKET_NAME = "ranpix.sock"
SUPPORTED = (".jpg", ".jpeg", ".png", ".webp", ".gif", ".bmp", ".tiff")
MIME = {
    ".jpg": "image/jpeg", ".jpeg": "image/jpeg", ".png": "image/png",
    ".webp": "image/webp", ".gif": "image/gif", ".bmp": "image/bmp",
    ".tiff": "image/tiff",
}
SAFE_NAME = re.compile(r"^[^/\\]{1,128}$")
FORBIDDEN_ROOTS = ("/", "/bin", "/boot", "/dev", "/etc", "/lib", "/lib64",
                   "/proc", "/root", "/sbin", "/sys", "/usr")
VAR_DIR = os.environ.get("TRIM_PKGVAR") or os.path.join(os.path.dirname(os.path.abspath(__file__)), "var")
ETC_DIR = os.environ.get("TRIM_PKGETC") or os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(ETC_DIR, "config.json")
LOG_PATH = os.path.join(VAR_DIR, "server.log")
SOCKET_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), SOCKET_NAME)
BOUND_PORT = DEFAULT_PORT
GATEWAY_READY = False

try:
    os.makedirs(VAR_DIR, exist_ok=True)
except OSError:
    pass


def log(msg):
    line = "%s %s" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg)
    try:
        with open(LOG_PATH, "a", encoding="utf-8") as fh:
            fh.write(line + "\n")
    except OSError:
        pass
    print(line, flush=True)


def valid_port(value):
    try:
        p = int(value)
    except (TypeError, ValueError):
        return 0
    return p if 1024 <= p <= 65535 else 0


def valid_ttl(value):
    try:
        n = int(value)
    except (TypeError, ValueError):
        return 0
    return n if 1 <= n <= 3600 else 0


def _storage_roots():
    """飞牛 NAS 存储卷 + 应用已授权的数据目录；无则为空（表示非 NAS 环境）。"""
    roots = []
    for key in ("TRIM_DATA_ACCESSIBLE_PATHS", "TRIM_DATA_SHARE_PATHS"):
        for c in os.environ.get(key, "").split(os.pathsep):
            if c and os.path.isabs(c):
                roots.append(os.path.normpath(c))
    try:
        for n in os.listdir("/"):
            if re.fullmatch(r"vol\d+", n) or re.fullmatch(r"volume\d+", n):
                roots.append(os.path.normpath("/" + n))
    except OSError:
        pass
    return roots


def is_nas_storage(path):
    path = os.path.normpath(path or "")
    if not os.path.isabs(path):
        return False
    for r in _storage_roots():
        prefix = r.rstrip("/\\") + os.sep
        if path == r or path.startswith(prefix):
            return True
    return False


def valid_root(value):
    """Return (normalised_path, error). Empty value means the default share."""
    raw = (value or "").strip()
    if not raw:
        return "", ""
    path = os.path.normpath(raw)
    if not os.path.isabs(path):
        return "", "图片根目录必须是绝对路径"
    if path in FORBIDDEN_ROOTS or path.startswith("/etc/") or path.startswith("/proc/"):
        return "", "出于安全考虑，不允许把系统目录作为图片根目录"
    # NAS 上只允许存储卷/授权目录，杜绝把 /tmp 等系统目录设为图库被枚举成 API
    if _storage_roots() and not is_nas_storage(path):
        return "", "图片根目录必须位于 NAS 存储卷（/vol1 等）或应用已授权的数据目录内"
    if not os.path.isdir(path):
        return "", "目录不存在：%s" % path
    try:
        with os.scandir(path) as it:
            next(it, None)
    except OSError as exc:
        return "", "目录不可读：%s。本次设置未保存（授权方法见「使用说明」）" % (
            exc.strerror or "权限不足")
    return path, ""


def detect_share():
    """Locate the fnOS data-share created for this app."""
    for key in ("TRIM_DATA_ACCESSIBLE_PATHS", "TRIM_DATA_SHARE_PATHS"):
        for candidate in os.environ.get(key, "").split(":"):
            if candidate and os.path.isdir(candidate):
                return candidate
    base = os.path.join("/var/apps", APPNAME, "shares")
    preferred = os.path.join(base, APPNAME)
    if os.path.isdir(preferred):
        return preferred
    try:
        subs = sorted(os.path.join(base, n) for n in os.listdir(base)
                      if os.path.isdir(os.path.join(base, n)))
        if subs:
            return subs[0]
    except OSError:
        pass
    return preferred


def lan_ipv4():
    """Best-effort LAN IPv4 of this NAS. UDP connect sends no packet, it just
    asks the kernel which source address the default route would use."""
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("223.5.5.5", 80))
        ip = s.getsockname()[0]
        s.close()
        if ip and not ip.startswith("127."):
            return ip
    except OSError:
        pass
    return ""


def direct_base(cfg, host_header=""):
    """URL that opens in ANY browser without a fnOS login token.

    /app/<app>/ is guarded by fnOS unified authentication: a gateway URL
    copied out of the mobile app into a normal browser answers `invalid token`.
    The plain TCP port has no such requirement, so that is what we share.
    """
    host = (host_header or "").strip()
    if host.startswith("[") and "]" in host:
        host = host[1:host.find("]")]
    else:
        host = host.split(":")[0]
    try:
        addr = ipaddress.ip_address(host)
        ok = addr.version == 4 and not addr.is_loopback and not addr.is_unspecified
    except ValueError:
        ok = False
    if not ok:
        host = lan_ipv4() or host
    if not host:
        host = "127.0.0.1"
    return "http://%s:%d" % (host, cfg["port"])


def valid_theme(value):
    return value if value in ("auto", "light", "dark") else "auto"


def load_config():
    cfg = {"image_root": "", "port": DEFAULT_PORT, "cache_ttl": 30, "theme": "auto",
           "cleanup_uploads": 0, "deep_scan": 0}
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
            if isinstance(data, dict):
                cfg.update({k: v for k, v in data.items() if k in cfg})
    except (OSError, ValueError):
        pass
    port = valid_port(cfg.get("port"))
    if not port:
        port = valid_port(os.environ.get("RANPIX_PORT") or
                          os.environ.get("PORT") or
                          os.environ.get("TRIM_SERVICE_PORT")) or DEFAULT_PORT
    cfg["port"] = port
    root = (cfg.get("image_root") or "").strip()
    if not root:
        root = (os.environ.get("RANPIX_IMAGE_ROOT") or
                os.environ.get("IMAGE_ROOT") or "").strip()
    cfg["image_root"] = os.path.normpath(root) if root else detect_share()
    cfg["cache_ttl"] = valid_ttl(cfg.get("cache_ttl")) or 30
    cfg["theme"] = valid_theme(cfg.get("theme"))
    return cfg


def save_config(cfg):
    with open(CONFIG_PATH, "w", encoding="utf-8") as fh:
        json.dump({"image_root": cfg.get("image_root", ""),
                   "port": cfg["port"],
                   "cache_ttl": cfg["cache_ttl"],
                   "theme": valid_theme(cfg.get("theme")),
                   "cleanup_uploads": 1 if cfg.get("cleanup_uploads") else 0,
                   "deep_scan": 1 if cfg.get("deep_scan") else 0}, fh,
                  ensure_ascii=False, indent=2)
    try:
        os.chmod(CONFIG_PATH, 0o666)
    except OSError:
        pass


# Per-device, per-category sequence cursors for the stream API. Visiting
# /<cat>?order=seq&t=<token> returns the next image in download order (mtime
# desc) and advances THAT token's cursor, so each device/rotator has its own
# independent progress. Stored in ETC_DIR so it survives restarts and updates.
# Shape: {token: {category: next_index}}; token "__default__" is the legacy
# no-token fallback so old copied URLs keep working.
SEQ_PATH = os.path.join(ETC_DIR, "seq_cursor.json")
SEQ_META_PATH = os.path.join(ETC_DIR, "seq_token_meta.json")
SEQ_TTL_DAYS = 30
SEQ_FIRST_USE_TTL_H = 48   # 新链接生成后 48 小时内未使用即失效
SEQ_DEFAULT = "__default__"
SAFE_SEQ_TOKEN = re.compile(r"^[A-Za-z0-9_-]{1,64}$")
_seq_lock = threading.Lock()


def load_seq_cursors():
    try:
        with open(SEQ_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            out = {}
            for k, v in data.items():
                if isinstance(v, dict):
                    out[str(k)] = {str(c): max(0, int(i)) for c, i in v.items()
                                   if isinstance(i, (int, float))}
                else:
                    # migrate legacy flat {category: index} -> __default__
                    legacy = out.setdefault(SEQ_DEFAULT, {})
                    try:
                        legacy[str(k)] = max(0, int(v))
                    except (ValueError, TypeError):
                        pass
            return out
    except (OSError, ValueError):
        pass
    return {}


def save_seq_cursors(cursors):
    tmp = SEQ_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(cursors, fh, ensure_ascii=False, indent=2)
    os.replace(tmp, SEQ_PATH)
    try:
        os.chmod(SEQ_PATH, 0o666)
    except OSError:
        pass


def load_seq_meta():
    """每个 token 的最后活动时间 {token: unix_ts}，与游标分开存储。"""
    try:
        with open(SEQ_META_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            return {str(k): float(v) for k, v in data.items()
                    if isinstance(v, (int, float))}
    except (OSError, ValueError):
        pass
    return {}


def save_seq_meta(meta):
    tmp = SEQ_META_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(meta, fh, ensure_ascii=False, indent=2)
    os.replace(tmp, SEQ_META_PATH)
    try:
        os.chmod(SEQ_META_PATH, 0o666)
    except OSError:
        pass


def purge_stale_seq_tokens(cursors, meta, now):
    """历史 token 补记活动时间；撤销连续 SEQ_TTL_DAYS 天未活动的 token。
    返回被撤销的 token 列表。调用方负责持久化两个字典。"""
    for t in cursors:
        if t not in meta:
            meta[t] = now
    cutoff = now - SEQ_TTL_DAYS * 86400
    stale = [t for t, ts in meta.items() if ts < cutoff]
    for t in stale:
        cursors.pop(t, None)
        meta.pop(t, None)
    return stale


def seq_token_created(tok):
    """从 tok<base36(ms)><random> 解析链接生成时间；异常格式返回 None（不限制）。"""
    if not tok.startswith("tok") or len(tok) < 11:
        return None
    part = tok[3:11]          # 当前纪元下 Date.now().toString(36) 恒为 8 位
    try:
        ms = int(part, 36)
    except ValueError:
        return None
    ts = ms / 1000.0
    # 只接受 2000 年之后、且不晚于当前时间一天的合理值，避免误伤自定义 token
    if ts < 946684800 or ts > time.time() + 86400:
        return None
    return ts


# Global deletion blacklist. A wallhaven ID added here is skipped by every
# collection task, regardless of category; the file lives beside config.json
# in ETC_DIR so it survives app updates and is shared across all tasks.
BLACKLIST_PATH = os.path.join(ETC_DIR, "blacklist.json")
CUSTOM_API_PATH = os.path.join(ETC_DIR, "custom_apis.json")
CUSTOM_API_TAGS_PATH = os.path.join(ETC_DIR, "custom_api_tags.json")
PUSH_INTERVAL_PATH = os.path.join(ETC_DIR, "push_intervals.json")
# 令牌桶：rate=每秒补充令牌数，burst=桶容量。正常轮播远低于此，仅兜底防刷。
_RATE_LIMIT = {"enabled": True, "rate": 30.0, "burst": 60}
_rate_buckets = {}
_rate_lock = threading.Lock()
_blacklist_lock = threading.RLock()
_custom_api_lock = threading.RLock()
_push_lock = threading.RLock()
# 运行时节流状态；key=(客户端标识, 接口key)，value=(上次推送秒, 上次推送图片路径)
_push_state = {}
_push_cfg = {"mtime": None, "data": {}}


# 每个目录的图片 ID 索引文件名。旧名 downloaded.txt / imageid.list 首次访问时自动迁移。
IMAGE_ID_LIST = "imageid.list.txt"
_LEGACY_ID_LISTS = ("downloaded.txt", "imageid.list")


def imageid_list_path(folder):
    """返回 folder 的图片 ID 索引路径；旧名文件存在且新文件不存在时原子改名
    迁移（downloaded.txt / imageid.list → imageid.list.txt），已有 ID 记录零丢失。
    改名失败则回退读旧文件。"""
    new = os.path.join(folder, IMAGE_ID_LIST)
    if not os.path.exists(new):
        for legacy in _LEGACY_ID_LISTS:
            old = os.path.join(folder, legacy)
            if os.path.exists(old):
                try:
                    os.replace(old, new)
                except OSError:
                    return old
                break
    return new


def image_wid(path):
    """Return the wallhaven id from a stored filename.

    Collected files are named wallhaven-<id>.<ext> and imageid.list.txt stores
    the bare <id>; both match the API item's `id` used by the collector.
    """
    stem = os.path.splitext(os.path.basename(path))[0]
    if stem.lower().startswith("wallhaven-"):
        return stem[len("wallhaven-"):].strip().lower()
    return ""


def load_blacklist():
    with _blacklist_lock:
        try:
            with open(BLACKLIST_PATH, "r", encoding="utf-8") as fh:
                data = json.load(fh)
            if isinstance(data, dict):
                data = data.get("ids")
            if isinstance(data, list):
                return {str(x).strip().lower() for x in data if str(x).strip()}
        except (OSError, ValueError):
            pass
        return set()


def save_blacklist(ids):
    with _blacklist_lock:
        tmp = BLACKLIST_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump({"ids": sorted(ids)}, fh, ensure_ascii=False, indent=2)
        os.replace(tmp, BLACKLIST_PATH)
        try:
            os.chmod(BLACKLIST_PATH, 0o666)
        except OSError:
            pass


def add_blacklist(wid):
    wid = str(wid or "").strip().lower()
    if not wid:
        return False
    with _blacklist_lock:
        ids = load_blacklist()
        if wid in ids:
            return False
        ids.add(wid)
        save_blacklist(ids)
    return True


def add_downloaded_records(folder, wids):
    """把采集图 ID 登记到指定目录的 imageid.list.txt（幂等、去重、大小写不敏感）。

    imageid.list.txt 的语义 = 所在文件夹的图片索引：压缩备份把采集图复制进备份
    目录时，必须同步把 ID 写进该目录自己的索引，保持索引与文件一致。
    自传图取不到 ID，不写。Returns 实际新增的记录条数。
    """
    ids = {str(w).strip().lower() for w in wids if str(w or "").strip()}
    if not ids:
        return 0
    state = imageid_list_path(folder)
    try:
        with open(state, "r", encoding="utf-8") as fh:
            lines = fh.readlines()
    except OSError:
        lines = []
    have = {ln.strip().lower() for ln in lines if ln.strip()}
    add = sorted(ids - have)
    if not add:
        return 0
    tmp = state + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as fh:
            for ln in lines:
                fh.write(ln if ln.endswith("\n") else ln + "\n")
            for w in add:
                fh.write(w + "\n")
        os.replace(tmp, state)
        return len(add)
    except OSError:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return 0


def remove_downloaded_records(wids):
    """从所有分类（含压缩备份目录）的 imageid.list.txt 中批量移除采集图 ID。

    imageid.list.txt 的语义 = 所在文件夹的当前图片名单：删图/补拉黑后必须同步
    移除对应记录，避免「有记录无文件」的历史噪音。自传图无 ID，不受影响。
    Returns 实际移除的记录条数。
    """
    ids = {str(w).strip().lower() for w in wids if str(w or "").strip()}
    if not ids:
        return 0
    root = load_config()["image_root"]
    removed = 0
    folders = []
    for name in categories():
        folders.append(os.path.join(root, name) if name else root)
    for folder in backup_folders():
        if folder and folder not in folders:
            folders.append(folder)
    for folder in folders:
        state = imageid_list_path(folder)
        try:
            with open(state, "r", encoding="utf-8") as fh:
                lines = fh.readlines()
        except OSError:
            continue
        keep = [ln for ln in lines if ln.strip().lower() not in ids]
        if len(keep) == len(lines):
            continue
        tmp = state + ".tmp"
        try:
            with open(tmp, "w", encoding="utf-8") as fh:
                fh.writelines(keep)
            os.replace(tmp, state)
            removed += len(lines) - len(keep)
        except OSError:
            try:
                os.unlink(tmp)
            except OSError:
                pass
    return removed


def remove_downloaded_records_in(folder, wids):
    """仅从指定文件夹的 imageid.list.txt 移除 ID（移动同步用，不动其他目录）。"""
    ids = {str(w).strip().lower() for w in wids if str(w or "").strip()}
    if not ids:
        return 0
    state = imageid_list_path(folder)
    try:
        with open(state, "r", encoding="utf-8") as fh:
            lines = fh.readlines()
    except OSError:
        return 0
    keep = [ln for ln in lines if ln.strip().lower() not in ids]
    if len(keep) == len(lines):
        return 0
    tmp = state + ".tmp"
    try:
        with open(tmp, "w", encoding="utf-8") as fh:
            fh.writelines(keep)
        os.replace(tmp, state)
        return len(lines) - len(keep)
    except OSError:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return 0


def sync_move_records(moves):
    """跨分类移动的记录同步：源分类删记录、目标分类加记录，不拉黑。

    moves = [(wid, [源分类, ...], 目标分类), ...]，来自 per_category_missing。
    这样文件管理器移动图片后，imageid.list.txt 会跟着文件走，既不会误拉黑，
    也不会让采集任务把「已移动」的图当成新图重复下载。
    """
    root = load_config()["image_root"]
    changed = 0
    for wid, sources, dst in moves:
        for src in sources:
            src_folder = os.path.join(root, src) if src else root
            changed += remove_downloaded_records_in(src_folder, [wid])
        dst_folder = os.path.join(root, dst) if dst else root
        changed += add_downloaded_records(dst_folder, [wid])
    return changed


# 自传图指纹墓碑：独立文件，绝不与采集图 ID 黑名单混用。
# 只有开启「清理自传图」开关后，删除自传图时才会写入其 SHA-256，
# 供删图联动与魔术师全局清理按内容识别同一张自传图的所有副本。
UPLOAD_HASH_PATH = os.path.join(ETC_DIR, "upload_hashes.json")
_upload_hash_lock = threading.RLock()


def file_sha256(path):
    """Return the SHA-256 hex digest of a file's bytes (streamed)."""
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def load_upload_hashes():
    with _upload_hash_lock:
        try:
            with open(UPLOAD_HASH_PATH, "r", encoding="utf-8") as fh:
                data = json.load(fh)
            if isinstance(data, dict):
                data = data.get("hashes")
            if isinstance(data, list):
                return {str(x).strip().lower() for x in data if str(x).strip()}
        except (OSError, ValueError):
            pass
        return set()


def save_upload_hashes(hashes):
    with _upload_hash_lock:
        tmp = UPLOAD_HASH_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump({"hashes": sorted(hashes)}, fh, ensure_ascii=False, indent=2)
        os.replace(tmp, UPLOAD_HASH_PATH)
        try:
            os.chmod(UPLOAD_HASH_PATH, 0o666)
        except OSError:
            pass


def add_upload_hash(path):
    """立墓碑：记录一张自传图的内容指纹。返回 (digest, is_new)。"""
    digest = file_sha256(path)
    with _upload_hash_lock:
        hashes = load_upload_hashes()
        is_new = digest not in hashes
        if is_new:
            hashes.add(digest)
            save_upload_hashes(hashes)
    return digest, is_new


def per_category_missing(cats=None, root=None):
    """按分类判定「有记录无文件」，并区分外部删除与跨目录移动。

    imageid.list.txt 记录属于具体分类目录，判定按「记录所在分类」进行：某分类有
    记录但该分类已无对应采集图 = 待处理。再区分两种情况：

      * 跨目录移动：该 ID 出现在另一个「有文件但没有该 ID 记录」的分类。文件
        管理器移动不会改 imageid.list.txt，所以源分类残留记录、目标分类缺记录。
        -> 判为移动，同步记录（源删、目标加），不拉黑、不清文件。
      * 外部删除：现存副本都在「有记录」的分类里（如 Dailyup↔Wallhaven 压缩备
        份，两目录记录都齐全）。删了 Dailyup 的图但 Wallhaven 副本还在 -> 判为
        删除，拉黑并由魔术师全局清副本。

    Returns (missing_set, detail, scanned_total, moves)：
      missing_set = 判为外部删除的 ID 合集（要拉黑）
      detail = {分类名: [该分类缺失且判为删除的 ID, ...]}
      scanned_total = 扫描过的记录总数（日志用）
      moves = [(wid, [源分类, ...], 目标分类), ...] 判为移动、待同步记录
    """
    cfg = load_config()
    if root is None:
        root = cfg["image_root"]
    if cats is None:
        cats = categories()
    # 第一遍：每个分类的下载记录集合、现存采集图 ID 集合
    recorded_by = {}
    present_by = {}
    scanned = 0
    for name in cats:
        folder = os.path.join(root, name) if name else root
        try:
            with open(imageid_list_path(folder), "r",
                      encoding="utf-8") as fh:
                recorded = {line.strip().lower() for line in fh if line.strip()}
        except OSError:
            recorded = set()
        if recorded:
            scanned += len(recorded)
        recorded_by[name] = recorded
        pset = set()
        for p in cats[name]:
            wid = image_wid(p)
            if wid:
                pset.add(wid)
        present_by[name] = pset

    # 第二遍：按 wid 聚合「有记录无文件」的分类
    cand = {}
    for name in cats:
        for wid in recorded_by[name] - present_by[name]:
            cand.setdefault(wid, []).append(name)

    missing = set()
    detail = {}
    moves = []
    for wid, sources in cand.items():
        # 移动目标 = 有该文件、但没有该 ID 记录的分类（记录没跟上文件）
        dst = None
        for other in cats:
            if wid in present_by[other] and wid not in recorded_by[other]:
                dst = other
                break
        if dst is not None:
            moves.append((wid, sources, dst))
        else:
            missing.add(wid)
            for name in sources:
                detail.setdefault(name, []).append(wid)
    for name in detail:
        detail[name].sort()
    return missing, detail, scanned, moves


def sync_file_records():
    """补齐索引：把「目录里有采集图、但没有任何分类记录该 ID」的图登记到所在目录。

    修复一致性体检的 file_no_record。典型场景：
      * 索引文件整体丢失（被外部删除/清空）→ 按现存图片重建；
      * 用户把图片从 A 复制到 B → B 里这张图没有记录 → 补上，避免下次采集重复下载。

    必须在 sweep_missing_blacklist() 之前运行（用户定稿顺序）。跳过两类 ID：
      * 黑名单 ID：等魔术师第二步全局清理，不必补记录；
      * 移动候选 ID：本分类「有文件无记录」且另一分类「有记录无文件」。
        这是 per_category_missing 判「跨目录移动」的依据——若先补了记录，
        目标分类就变成「有文件有记录」，sweep 找不到目标，会误判成外部删除而拉黑。

    Returns (ok, payload)。
    """
    cfg = load_config()
    root = cfg["image_root"]
    cats = categories()
    blacklist = load_blacklist()

    # 备份目录按体检口径排除（压缩副本本就不计数）
    backup_abs = set()
    for _b in backup_folders():
        try:
            backup_abs.add(os.path.abspath(_b))
        except Exception:
            pass

    # 第一遍：记录集 + 现存集
    recorded_by = {}
    present_by = {}
    for name in cats:
        folder = os.path.join(root, name) if name else root
        try:
            with open(imageid_list_path(folder), "r", encoding="utf-8") as fh:
                recorded_by[name] = {ln.strip().lower() for ln in fh if ln.strip()}
        except OSError:
            recorded_by[name] = set()
        pset = set()
        for p in cats[name]:
            wid = image_wid(p)
            if wid:
                pset.add(wid)
        present_by[name] = pset

    # 移动候选：某分类「有记录无文件」的 ID（sweep 会据此判移动/删除，不能提前补）
    stale = set()
    for name in cats:
        stale |= recorded_by[name] - present_by[name]

    added = 0
    detail = {}
    for name in cats:
        folder = os.path.join(root, name) if name else root
        if os.path.abspath(folder) in backup_abs:
            continue
        need = (present_by[name] - recorded_by[name]) - blacklist - stale
        if not need:
            continue
        n = add_downloaded_records(folder, need)
        if n:
            added += n
            detail[name] = n
    if added:
        _cache["ts"] = 0.0
    log("sync file records: added %d records (%s); skipped %d stale / %d blacklisted"
        % (added, {k: v for k, v in detail.items()}, len(stale), len(blacklist)))
    return True, {"ok": True, "records_added": added, "detail": detail,
                  "skipped_stale": len(stale)}


def sweep_missing_blacklist():
    """补拉黑：把「分类有记录但文件已不在」的 ID 写入全局黑名单。

    用户在文件管理器删图后该分类里图没了、记录还在；按分类判定（见
    per_category_missing）才能识别，即便压缩备份目录还有同 ID 副本。拉黑后由
    魔术师全局清掉所有副本。任务在单线程 worker 串行执行，且此处早于
    wh_collect 的清空目录逻辑，不会把正在下载的图误判为已删除。Returns (ok, payload).
    """
    _cache["ts"] = 0.0                  # force rescan to see external deletions
    cfg = load_config()
    cats = categories()
    missing, detail, scanned, moves = per_category_missing(cats, cfg["image_root"])

    added = 0
    for wid in sorted(missing):
        if add_blacklist(wid):
            added += 1
    # 同步移除失效记录：imageid.list.txt = 当前存在的图片名单，文件不在了记录也删。
    # 已拉黑但残留的旧记录同样清掉，避免历史噪音一直挂在体检里。
    records_removed = remove_downloaded_records(missing)
    # 跨目录移动：记录跟着文件走（源删、目标加），绝不拉黑、不删文件。
    move_records = sync_move_records(moves)
    if moves or missing:
        _cache["ts"] = 0.0
    log("magic sweep: %d recorded IDs, %d missing by-category (%s), "
        "%d newly blacklisted, %d stale records removed, %d moves synced"
        % (scanned, len(missing),
           {k: len(v) for k, v in detail.items()}, added, records_removed,
           len(moves)))
    return True, {"ok": True, "scanned": scanned, "missing": len(missing),
                  "added": added, "records_removed": records_removed,
                  "moves": len(moves), "move_records": move_records,
                  "total": len(load_blacklist()),
                  "detail": {k: v[:20] for k, v in detail.items()},
                  "move_detail": [(w, s, d) for w, s, d in moves[:20]]}


def consistency_check(deep=None):
    """只读体检：统计索引/删除/拉黑三者的偏差，绝不修改任何文件。

    Returns:
      in_blacklist_with_file: 已进黑名单但分类里仍有文件的 ID（等待魔术师清理）
      recorded_no_file: imageid.list.txt 有记录但所有分类都无文件的 ID（sweep 会补拉黑并清理记录）
      file_no_record: 分类里有采集图但没有任何 imageid.list.txt 记录该 ID
      blacklist_total / recorded_total / collected_files: 规模参考
    """
    cfg = load_config()
    if deep is None:
        deep = bool(cfg.get("deep_scan"))
    root = cfg["image_root"]
    cats = categories()
    blacklist = load_blacklist()

    # 分类里现存的采集图 ID 集合（不含压缩备份目录）
    # 备份目录（如 Wallhaven）会被 discover 当成普通分类扫进来，里面的图是
    # 压缩任务生成的原图副本，文件名沿用 wallhaven-<id>，本就不写下载记录；
    # 若不排除，会被误判成「有文件无记录」。按备份目录绝对路径排除，
    # 与 wid_index() 用 backup_folders() 单独标记备份副本的口径一致。
    backup_abs = set()
    for _b in backup_folders():
        try:
            backup_abs.add(os.path.abspath(_b))
        except Exception:
            pass
    files_by_wid = {}
    for name, paths in cats.items():
        _folder = os.path.abspath(os.path.join(root, name) if name else root)
        if _folder in backup_abs:
            continue
        for p in paths:
            wid = image_wid(p)
            if wid:
                files_by_wid.setdefault(wid, []).append(p)
    present = set(files_by_wid)

    # 所有分类 imageid.list.txt 的记录合集
    recorded = set()
    for name in cats:
        folder = os.path.join(root, name) if name else root
        try:
            with open(imageid_list_path(folder), "r",
                      encoding="utf-8") as fh:
                recorded.update(line.strip().lower() for line in fh if line.strip())
        except OSError:
            pass

    in_blacklist_with_file = sorted(blacklist & present)
    # recorded_no_file 与魔术师同一口径：按分类判定「有记录无文件」（见
    # per_category_missing）。不能用全局并集 recorded - present，否则删了某分类
    # 的图、备份目录还有副本时会误报正常。
    missing_set, missing_detail, _, moves = per_category_missing(cats, root)
    recorded_no_file = sorted(missing_set)   # 只含判为删除的，跨目录移动不计入
    file_no_record = sorted(present - recorded)

    # 备份目录里黑名单命中的 ID（魔术师全局清理的另一处目标）
    backup_hits = 0
    for wid, entries in wid_index().items():
        if wid in blacklist and any(tag is None for _p, tag in entries):
            backup_hits += 1

    # 坏图（尾标记缺失或底部绿条）只读计数，与魔术师第三步同口径：只统计现存的
    # 采集图。categories() 有 TTL 缓存，_file_intact 对已删除文件也返回 False，
    # 不去重/不过滤会把陈旧路径误报成坏图。
    if deep:
        if time.time() - _GREEN_SCAN["ts"] < 300:
            broken_images = _GREEN_SCAN["count"]
        else:
            _cand = [p for p, _t in _deep_candidates()]
            _DEEP_STATE["est"] = _deep_estimate(_cand)
            if _DEEP_STATE["est"] > 30 or _DEEP_STATE["running"]:
                broken_images = None      # 预估超时或后台在跑：先别卡住请求
            else:
                broken_images = len(_deep_scan(_cand, _DEEP_STATE))
                _GREEN_SCAN["count"] = broken_images
                _GREEN_SCAN["ts"] = time.time()
    else:
        # 关闭深度扫描：只用最早的容器尾标记判定，不跑 ffmpeg，几乎零开销
        broken_images = 0
        _seen = set()
        for _p, _tag in all_image_paths():
            _r = os.path.abspath(_p)
            if _r in _seen:
                continue
            _seen.add(_r)
            if os.path.isfile(_r) and image_wid(_r) and not _file_intact(_r):
                broken_images += 1
    return {
        "ok": True,
        "broken_images": broken_images,
        "deep_est": round(_DEEP_STATE["est"], 1) if deep else 0,
        "in_blacklist_with_file": len(in_blacklist_with_file),
        "recorded_no_file": len(recorded_no_file),
        "file_no_record": len(file_no_record),
        "backup_blacklist_hits": backup_hits,
        "blacklist_total": len(blacklist),
        "recorded_total": len(recorded),
        "collected_files": sum(len(v) for v in files_by_wid.values()),
        "samples": {
            "in_blacklist_with_file": in_blacklist_with_file[:8],
            "recorded_no_file": recorded_no_file[:8],
            "file_no_record": file_no_record[:8],
        },
        "missing_by_category": {
            k: v[:20] for k, v in missing_detail.items()
        },
        "moves_pending": len(moves),          # 只读不修；魔术师/采集前 sweep 会同步这些移动记录
        "move_detail": [(w, s, d) for w, s, d in moves[:20]],
    }


def purge_blacklisted_in_category(category):
    """批量删除当前分类里所有 ID 已进入全局黑名单的采集图。

    只处理文件名形如 wallhaven-<id>.<ext> 的采集图（image_wid 能取到 ID）；
    用户自己上传的图片取不到 ID，绝不会被删。Returns (ok, payload).
    """
    cats = categories()
    canonical, _amb = resolve_category(category, cats)
    if canonical is None:
        return False, "分类不存在"
    paths = cats.get(canonical) or []
    blacklist = load_blacklist()
    removed = 0
    failed = 0
    for p in list(paths):
        wid = image_wid(p)
        if not wid or wid not in blacklist:
            continue
        try:
            os.unlink(p)
            removed += 1
        except OSError:
            failed += 1
    if removed:
        _cache["ts"] = 0.0                  # force rescan to see deletions
    remaining = len(categories().get(canonical) or [])
    log("magic purge %s: %d removed, %d failed" % (canonical, removed, failed))
    return True, {"ok": True, "removed": removed, "failed": failed,
                  "remaining": remaining}


def purge_blacklisted_everywhere(category=None, cleanup_uploads=None):
    """魔术师全局清理：删除所有目录里黑名单命中的采集图；开关开时再清自传图。

    采集图按 wid 索引命中黑名单删除；自传图（取不到 ID）在 cleanup_uploads
    开启时按指纹墓碑删除，关闭时一律不碰。两条链路互不重叠。
    category 仅用于单独统计当前接口分类删了几张，方便前端修正 x/xx。
    Returns (ok, payload).
    """
    cats = categories()
    canonical = None
    if category:
        canonical, _amb = resolve_category(category, cats)
        if canonical is None:
            return False, "分类不存在"
    if cleanup_uploads is None:
        cleanup_uploads = bool(load_config().get("cleanup_uploads"))
    blacklist = load_blacklist()
    removed = failed = in_cat = in_backup = 0
    seen = set()
    purged_wids = set()
    for wid, entries in wid_index().items():
        if wid not in blacklist:
            continue
        for path, tag in entries:
            real = os.path.abspath(path)
            if real in seen:
                continue
            seen.add(real)
            if not os.path.isfile(path):
                continue
            try:
                os.unlink(path)
                removed += 1
                # 删了采集图副本就登记清记录（含备份目录副本）：索引 =
                # 文件夹现存名单，副本没了对应目录的记录也要跟着清。
                purged_wids.add(wid)
                if canonical is not None and tag == canonical:
                    in_cat += 1
                if tag is None:
                    in_backup += 1
            except OSError:
                failed += 1
    # 同步移除被删采集图的下载记录（含备份目录副本，索引 = 文件夹现存名单）
    records_removed = remove_downloaded_records(purged_wids)

    # 自传图：开关打开时，按指纹墓碑删除所有内容命中的自传图副本
    up_removed = up_failed = up_cat = up_backup = 0
    if cleanup_uploads:
        hashes = load_upload_hashes()
        for digest in sorted(hashes):
            r, f, c, b = purge_hash_everywhere(digest, canonical)
            up_removed += r; up_failed += f; up_cat += c; up_backup += b
        if up_removed:
            _cache["ts"] = 0.0

    scanned = len(cats) + len(backup_folders())
    if removed or up_removed:
        _cache["ts"] = 0.0
    remaining = len(categories().get(canonical) or []) if canonical else 0
    log("magic purge all: %d uploaded + %d collected removed "
        "(%d in current category, %d in backup), %d failed, %d dirs"
        % (up_removed, removed, in_cat + up_cat, in_backup + up_backup,
           failed + up_failed, scanned))
    return True, {"ok": True, "removed": removed + up_removed,
                  "collected_removed": removed, "upload_removed": up_removed,
                  "records_removed": records_removed,
                  "failed": failed + up_failed,
                  "scanned_dirs": scanned,
                  "in_category": in_cat + up_cat,
                  "in_backup": in_backup + up_backup,
                  "remaining": remaining,
                  "cleanup_uploads": bool(cleanup_uploads)}


def purge_broken_images(category=None, deep=None):
    """魔术师第三步：扫描所有分类和备份目录，删除损坏（截断）的采集图。

    判定口径：容器尾标记缺失（JPEG 缺 FF D9 / PNG 缺 IEND / GIF 缺 0x3B）
    或底部有解码填充绿条（截断 JPEG 内容缺陷）。只处理带 wallhaven ID
    的采集图；自传图无 ID、不可恢复，一律不碰。删除后只清理「坏图所在
    目录」的下载记录，绝不加入黑名单，下次采集任务可重新下载该 ID。
    Returns (ok, payload).
    """
    cats = categories()
    canonical = None
    if category:
        canonical, _amb = resolve_category(category, cats)
    if deep is None:
        deep = _deep_enabled()
    candidates = _deep_candidates()
    scanned = len(candidates)
    if deep:
        _DEEP_STATE["est"] = _deep_estimate([p for p, _t in candidates])
        badset = set(_deep_scan([p for p, _t in candidates], _DEEP_STATE))
        broken = [t for t in candidates if t[0] in badset]
    else:
        # 关闭时只按容器尾标记扫，和最早版本一致
        broken = [t for t in candidates if not _file_intact(t[0])]
    removed = failed = in_cat = in_backup = 0
    by_folder = {}
    for real, tag in broken:
        try:
            os.unlink(real)
        except OSError:
            failed += 1
            continue
        removed += 1
        if tag is None:
            in_backup += 1
        elif canonical is not None and tag == canonical:
            in_cat += 1
        by_folder.setdefault(os.path.dirname(real), set()).add(image_wid(real))
    # 只清坏图所在目录的记录：别的目录若仍有同 ID 好图，其记录保留，避免重复下载
    records = 0
    for folder, wids in by_folder.items():
        records += remove_downloaded_records_in(folder, wids)
    if removed:
        _cache["ts"] = 0.0
        _GREEN_SCAN["ts"] = 0.0
    log("magic purge broken: %d/%d removed (%d in category, %d in backup), "
        "%d failed, %d records cleared" % (removed, scanned, in_cat, in_backup,
                                           failed, records))
    return True, {"ok": True, "bad_scanned": scanned, "bad_removed": removed,
                  "bad_records": records, "bad_failed": failed,
                  "bad_in_category": in_cat, "bad_in_backup": in_backup}


def purge_wid_everywhere(wid, canonical=None):
    """删除指定 wallhaven ID 在所有分类目录和备份目录里的副本。

    走 wid_index() 内存索引按 ID 直接定位，不再逐个目录 listdir。
    只认 wallhaven-<id> 命名的采集图；自传图取不到 ID，绝不会被删。
    canonical 用于单独统计当前接口分类里额外删了几张，方便前端修正 x/xx。
    Returns (removed, failed, scanned_dirs, in_category, in_backup).
    """
    wid = str(wid or "").strip().lower()
    if not wid:
        return 0, 0, 0, 0, 0
    removed = failed = in_cat = in_backup = 0
    seen = set()
    for path, tag in wid_index().get(wid, []):
        real = os.path.abspath(path)
        if real in seen:
            continue
        seen.add(real)
        if not os.path.isfile(path) or image_wid(path) != wid:
            continue
        try:
            os.unlink(path)
            removed += 1
            if canonical is not None and tag == canonical:
                in_cat += 1
            if tag is None:
                in_backup += 1
        except OSError:
            failed += 1

    scanned = len(categories()) + len(backup_folders())
    if removed:
        _cache["ts"] = 0.0
    log("sync delete wid=%s: %d copies removed (%d in category, %d in backup), "
        "%d failed, %d dirs" % (wid, removed, in_cat, in_backup, failed, scanned))
    return removed, failed, scanned, in_cat, in_backup


def all_image_paths():
    """所有图库路径 + 压缩备份目录路径，元素为 (path, tag)；tag=None 表示备份目录。"""
    out = []
    for name, plist in categories().items():
        for p in plist:
            out.append((p, name))
    for folder in backup_folders():
        try:
            for n in os.listdir(folder):
                fp = os.path.join(folder, n)
                if os.path.isfile(fp):
                    out.append((fp, None))
        except OSError:
            pass
    return out


def gallery_wids(skip_dir=None):
    """所有图库（各分类 + 压缩备份目录）里现存的采集图 ID 集合。
    skip_dir 下的图片不计入——压缩源若本身是分类，避免每张图自我命中。"""
    ids = set()
    skip = os.path.abspath(skip_dir) if skip_dir else None
    for p, _tag in all_image_paths():
        if skip and os.path.abspath(p).startswith(skip + os.sep):
            continue
        wid = image_wid(p)
        if wid:
            ids.add(wid)
    return ids


def purge_hash_everywhere(target_digest, canonical=None, skip=None):
    """删除所有目录里内容与 target_digest 相同的自传图（不含采集图、不含 skip 路径）。

    只处理取不到 wallhaven ID 的自传图：采集图一律走 wid 链路，避免混用两套墓碑。
    Returns (removed, failed, in_category, in_backup).
    """
    target_digest = str(target_digest or "").strip().lower()
    if not target_digest:
        return 0, 0, 0, 0
    skip = os.path.abspath(skip) if skip else None
    removed = failed = in_cat = in_backup = 0
    seen = set()
    for path, tag in all_image_paths():
        real = os.path.abspath(path)
        if real in seen or (skip and real == skip):
            continue
        seen.add(real)
        if image_wid(path):            # 采集图只走 wid 链路
            continue
        if not os.path.isfile(path):
            continue
        try:
            if file_sha256(path) != target_digest:
                continue
            os.unlink(path)
            removed += 1
            if canonical is not None and tag == canonical:
                in_cat += 1
            if tag is None:
                in_backup += 1
        except OSError:
            failed += 1
    if removed:
        _cache["ts"] = 0.0
    log("sync delete upload hash=%s: %d copies removed (%d in category, %d in backup), "
        "%d failed" % (target_digest[:12], removed, in_cat, in_backup, failed))
    return removed, failed, in_cat, in_backup


def delete_preview_image(category, index):
    """Delete the image shown at `index` in the preview's mtime-desc order.

    Mirrors the `order=recent&i=N` lookup in route() exactly so what the user
    sees is what gets removed. Returns (ok, payload).
    """
    ordered, canonical = preview_ordered(category)
    if not ordered:
        return False, "分类不存在或无图片"
    idx = index % len(ordered)          # preview wraps around at the end
    target = ordered[idx]
    if canonical is None:
        canonical = folder_of_image(target)
    wid = image_wid(target)
    name = os.path.basename(target)
    # 先立墓碑再删文件：写墓碑是幂等的原子落盘，一旦失败就中止删除，
    # 避免出现「文件已删、ID/指纹没进墓碑」导致残留副本无法被清理的偏差。
    digest = ""
    if wid:
        try:
            add_blacklist(wid)
        except OSError as exc:
            return False, "写入黑名单失败，已取消删除：%s" % exc
    elif load_config().get("cleanup_uploads"):
        # 自传图：仅在开关打开时按内容指纹立墓碑并联动清理相同副本
        try:
            digest, _new = add_upload_hash(target)
        except OSError as exc:
            return False, "写入指纹墓碑失败，已取消删除：%s" % exc
    try:
        os.unlink(target)
    except OSError as exc:
        return False, "删除失败：%s" % exc
    # 联动前强制刷新缓存，让索引重扫并把文件管理器外部新增的副本也纳入。
    # target 已按刷新前的预览序号锁定，刷新不会换掉删除目标。
    _cache["ts"] = 0.0
    synced = sync_failed = sync_dirs = sync_cat = sync_backup = 0
    up_synced = up_failed = up_cat = up_backup = 0
    records_removed = 0
    if wid:
        synced, sync_failed, sync_dirs, sync_cat, sync_backup = \
            purge_wid_everywhere(wid, canonical)
        records_removed = remove_downloaded_records([wid])
    elif digest:
        up_synced, up_failed, up_cat, up_backup = \
            purge_hash_everywhere(digest, canonical, skip=target)
    _cache["ts"] = 0.0                  # refresh gallery scan immediately
    # 列表已前移：原 idx 处现在就是下一张（末尾则回绕到第一张）。
    # 前端据此精确定位，避免只减 total、保持旧 pvIdx 造成取模基准错位。
    new_ordered, _new_canonical = preview_ordered(category)
    new_total = len(new_ordered)
    new_index = (idx % new_total) if new_total else 0
    log("deleted image: %s (wid=%s or hash=%s, synced=%d/%d)"
        % (target, wid or "n/a", digest[:12] or "n/a", synced, up_synced))
    return True, {"ok": True, "deleted": name, "wid": wid,
                  "new_index": new_index, "total": new_total,
                  "blacklisted": bool(wid), "records_removed": records_removed,
                  "synced": synced + up_synced,
                  "synced_failed": sync_failed + up_failed,
                  "synced_dirs": sync_dirs,
                  "synced_cat": sync_cat + up_cat,
                  "synced_backup": sync_backup + up_backup}


def _mtime_of(p):
    try:
        return os.path.getmtime(p)
    except OSError:
        return 0.0


def _ffmpeg_rotate_file(path, degrees):
    """Physically rotate one image in place via ffmpeg, atomically.

    Writes to a temp file in the same directory, then os.replace() over the
    original so a failure never leaves a half-written image. Deliberately
    lets mtime become "now": fnOS file manager keys its thumbnail cache on
    mtime, so a changed mtime forces it to regenerate the thumbnail in the
    new orientation. Returns (ok, error_or_None).
    """
    vf = {90: "transpose=1", 180: "hflip,vflip", 270: "transpose=2"}.get(degrees)
    if not vf:
        return False, "不支持的旋转角度"
    ffmpeg = shutil.which("ffmpeg") or "/usr/bin/ffmpeg"
    if not os.path.isfile(ffmpeg):
        return False, "服务器缺少 ffmpeg，无法旋转"
    try:
        st = os.stat(path)
    except OSError as exc:
        return False, "读取文件失败：%s" % exc
    ext = os.path.splitext(path)[1] or ".jpg"
    tmp = path + ".rot_tmp" + ext
    # ffmpeg 默认按 EXIF orientation 自动转正（与浏览器显示的方向一致），
    # 所以这里再 -vf 旋转的角度正好叠加在用户看到的方向上；
    # -map_metadata -1: 转正+旋转已烘进像素，清掉旧 orientation 避免看图软件二次旋转；
    # -q:v 2 仅在 JPEG 下生效，保证重编码画质。
    cmd = [ffmpeg, "-y", "-loglevel", "error", "-i", path,
           "-vf", vf, "-map_metadata", "-1", "-q:v", "2", tmp]
    try:
        proc = subprocess.run(cmd, stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE, timeout=60)
    except (OSError, subprocess.SubprocessError) as exc:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return False, "旋转命令执行失败：%s" % exc
    if proc.returncode != 0 or not os.path.isfile(tmp) or os.path.getsize(tmp) == 0:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        err = proc.stderr.decode("utf-8", "replace").strip()[:200]
        return False, "旋转失败：%s" % (err or "ffmpeg 退出码 %s" % proc.returncode)
    try:
        os.chmod(tmp, st.st_mode)
        os.replace(tmp, path)
        # NOTE: do NOT restore mtime. fnOS file manager only regenerates a
        # thumbnail when the source mtime changes; restoring it leaves the
        # old-orientation thumbnail cached forever.
    except OSError as exc:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return False, "写回文件失败：%s" % exc
    return True, None


def rotate_preview_image(category, index, degrees):
    """Rotate the image shown at `index` (mtime-desc order) physically on disk.

    Mirrors delete_preview_image() lookup so the rotated file is exactly what
    the preview shows. Collected images (with a wallhaven ID) are rotated in
    every category/backup copy. Returns (ok, payload).
    """
    if degrees not in (90, 180, 270):
        return False, "无效的旋转角度"
    ordered, canonical = preview_ordered(category)
    if not ordered:
        return False, "分类不存在或无图片"
    target = ordered[index % len(ordered)]
    if canonical is None:
        canonical = folder_of_image(target)
    wid = image_wid(target)
    name = os.path.basename(target)

    # 目标清单：采集图按 wid 联动所有副本（含备份目录）；自传图只转当前这一张
    targets = [(target, canonical)]
    if wid:
        seen = {os.path.abspath(target)}
        for p, tag in wid_index().get(wid, []):
            ap = os.path.abspath(p)
            if ap in seen or not os.path.isfile(p):
                continue
            seen.add(ap)
            targets.append((p, tag))

    ok_n = 0
    failed = []
    for p, _tag in targets:
        ok, err = _ffmpeg_rotate_file(p, degrees)
        if ok:
            ok_n += 1
        else:
            failed.append("%s: %s" % (os.path.basename(p), err))
    new_index = None
    if ok_n:
        _cache["ts"] = 0.0                  # refresh gallery scan so caches match
        # mtime now changed -> the image moves in the mtime-desc preview order.
        # Return its new index so the frontend can keep showing the same image.
        ordered2, _canon2 = preview_ordered(category)
        for idx2, p2 in enumerate(ordered2):
            if os.path.abspath(p2) == os.path.abspath(target):
                new_index = idx2
                break
    log("rotated image: %s by %d deg (wid=%s, %d/%d copies ok, %d failed)"
        % (target, degrees, wid or "n/a", ok_n, len(targets), len(failed)))
    payload = {"ok": ok_n > 0, "rotated": ok_n, "total": len(targets),
               "failed": failed, "wid": wid, "name": name, "degrees": degrees,
               "new_index": new_index}
    if not ok_n:
        payload["error"] = failed[0] if failed else "旋转失败"
        return False, payload
    return True, payload


def move_preview_image(category, index, target):
    """Move the image at `index` (mtime-desc order) into another category folder.

    App-internal deterministic move (scheme B): the file is moved and its
    imageid.list.txt record is moved with it (source removed, target added),
    so consistency checks never mistake it for a deletion. Only the single
    previewed file is moved; other copies/backups stay where they are.
    Returns (ok, payload).
    """
    cats = categories()
    ordered, canonical = preview_ordered(category)
    if not ordered:
        return False, {"error": "源分类不存在或无图片"}
    dst_canonical, _amb2 = resolve_category(target, cats)
    if dst_canonical is None:
        return False, {"error": "目标分类不存在"}
    idx = index % len(ordered)              # preview wraps around at the end
    src = ordered[idx]
    if canonical is None:
        canonical = folder_of_image(src, cats)
    if dst_canonical == canonical:
        return False, {"error": "源分类和目标分类相同"}
    name = os.path.basename(src)
    wid = image_wid(src)

    root = load_config()["image_root"]
    src_folder = os.path.join(root, canonical) if canonical else root
    dst_folder = os.path.join(root, dst_canonical) if dst_canonical else root
    dst = os.path.join(dst_folder, name)
    if os.path.abspath(src) == os.path.abspath(dst):
        return False, {"error": "源文件和目标文件相同"}
    if not os.path.isdir(dst_folder):
        try:
            os.makedirs(dst_folder)
        except OSError as exc:
            return False, {"error": "目标目录不可创建：%s" % exc}
    if os.path.exists(dst):
        return False, {"error": "目标目录已存在同名文件，未覆盖"}

    # 先移动文件（os.replace 在同分区内是原子的），再同步记录。
    # 只有采集图有 imageid.list.txt 记录；自传图不写记录，移动后无记录可同步。
    try:
        os.replace(src, dst)
    except OSError as exc:
        return False, {"error": "移动文件失败：%s" % exc}
    try:
        os.utime(dst, None)                  # 让飞牛缩略图缓存按 mtime 失效重生成
    except OSError:
        pass
    rec_added = rec_removed = 0
    if wid:
        rec_removed = remove_downloaded_records_in(src_folder, [wid])
        rec_added = add_downloaded_records(dst_folder, [wid])
    _cache["ts"] = 0.0                      # refresh gallery scan immediately
    log("moved image: %s -> %s (wid=%s, records -%d/+%d)"
        % (src, dst, wid or "n/a", rec_removed, rec_added))

    # 源文件被移走后，原分类少一张。返回新的预览下标，避免显示错位。
    ordered2, _canon2 = preview_ordered(category)
    total = len(ordered2)
    new_index = idx if ordered2 else 0
    if new_index >= total:
        new_index = max(0, total - 1)
    return True, {"ok": True, "moved": name, "wid": wid,
                  "from": canonical, "to": dst_canonical,
                  "new_index": new_index, "total": total,
                  "records_removed": rec_removed, "records_added": rec_added}


def preview_image_label(category, index):
    """左下角角标文案：采集图显示 wallhaven ID，自传图显示文件名前 6 个字符。

    排序严格镜像 route() 里的 order=recent&i=N，保证角标与当前预览图一致。
    """
    ordered, _canonical = preview_ordered(category)
    if not ordered:
        return ""
    target = ordered[index % len(ordered)]      # 与预览一致：末尾回绕
    wid = image_wid(target)
    if wid:
        return wid
    return os.path.basename(target)[:6]


def preview_image_info(category, index):
    """当前预览图的文件名、真实分辨率与体积，供「图片信息」浮窗展示。
    排序严格镜像 route() 的 order=recent&i=N，与 label 保持同一张。
    分辨率取文件物理像素（旋转写盘后即为正确方向），用系统 ffprobe。
    """
    ordered, _canonical = preview_ordered(category)
    if not ordered:
        return {"ok": False}
    target = ordered[index % len(ordered)]
    name = os.path.basename(target)
    try:
        size = os.path.getsize(target)
    except OSError:
        size = 0
    width = height = 0
    try:
        _ff, ffprobe = compress_tools()
        if ffprobe:
            width, height = _img_dims(ffprobe, target)
    except Exception:
        pass
    return {"ok": True, "name": name, "width": width, "height": height, "size": size}


def preview_image_broken(category, index):
    """当前预览图是否为损坏（截断）的采集图；自传图/完好图返回 False。

    判定口径与魔术师/体检一致：容器尾标记缺失或底部有解码填充绿条。排序严格镜像
    order=recent&i=N，与 label 保持同一张，避免提示与画面错位。
    """
    ordered, _canonical = preview_ordered(category)
    if not ordered:
        return False
    target = ordered[index % len(ordered)]
    if not image_wid(target):          # 自传图取不到 ID，走普通删除，不弹此提示
        return False
    return _file_broken(target)


def _preview_new_index(category, wid, fallback):
    """按 mtime-desc 重新定位某 wid 的下标，返回 (index, total)。"""
    ordered, _canonical = preview_ordered(category)
    total = len(ordered)
    for i, p in enumerate(ordered):
        if image_wid(p) == wid:
            return i, total
    return (min(fallback, total - 1) if total else 0), total


def delete_broken_preview(category, index):
    """删除预览中的当前坏图 + 清该目录下载记录，不加黑名单（下次采集可重下）。

    只删当前这一张，不动其他目录同 ID 副本（全局清理交给魔术师）。
    Returns (ok, payload).
    """
    ordered, canonical = preview_ordered(category)
    if not ordered:
        return False, "分类不存在或无图片"
    idx = index % len(ordered)
    target = ordered[idx]
    if canonical is None:
        canonical = folder_of_image(target)
    wid = image_wid(target)
    name = os.path.basename(target)
    if not _file_broken(target):
        return False, "这张图片是完好的，无需按坏图删除"
    if not wid:
        return False, "自传图请直接使用删除按钮"
    try:
        os.unlink(target)
    except OSError as exc:
        return False, "删除失败：%s" % exc
    records = remove_downloaded_records_in(os.path.dirname(target), [wid])
    _cache["ts"] = 0.0
    _GREEN_SCAN["ts"] = 0.0
    _green_cache_save()
    new_index, total = _preview_new_index(category, wid, idx)
    log("deleted broken preview: %s (wid=%s, records=%d)" % (target, wid, records))
    return True, {"ok": True, "deleted": name, "wid": wid,
                  "records_removed": records,
                  "new_index": new_index, "total": total}


def recollect_broken_preview(category, index):
    """按当前坏图的 wallhaven ID 重新下载原图并原子替换，恢复下载记录。

    源站本身截断（下载多次都不完整）时返回明确错误，让前端提示改用删除。
    Returns (ok, payload).
    """
    ordered, canonical = preview_ordered(category)
    if not ordered:
        return False, "分类不存在或无图片"
    idx = index % len(ordered)
    target = ordered[idx]
    if canonical is None:
        canonical = folder_of_image(target)
    wid = image_wid(target)
    if not wid:
        return False, "自传图无法重新采集，请选择删除"
    if not _file_broken(target):
        return False, "这张图片是完好的，无需重新采集"
    # 全局 API Key（为空时 Wallhaven 只给 SFW，NSFW 图可能拿不到）
    key = ""
    try:
        with open(FETCH_CONFIG_PATH, "r", encoding="utf-8") as fh:
            key = str((json.load(fh) or {}).get("api_key") or "").strip()
    except (OSError, ValueError):
        pass
    # 1) 单图 API 取原图地址
    path_url = ""
    for attempt in range(3):
        try:
            raw = wh_request("https://wallhaven.cc/api/v1/w/" + wid, key, timeout=40)
            data = (json.loads(raw.decode("utf-8")) or {}).get("data") or {}
            path_url = data.get("path") or ""
            if path_url:
                break
        except Exception as exc:
            log("recollect meta %s attempt %d: %s" % (wid, attempt + 1, exc))
        time.sleep(1)
    if not path_url:
        return False, "无法获取原图地址（API 不可用或该 ID 已失效），请稍后重试或选择删除"
    # 2) 下载并按「写入文件名」的扩展名校验完整性
    name = os.path.basename(target)
    blob = None
    try:
        blob = wh_download_verified(path_url, key, name, timeout=120)
    except Exception as exc:
        log("recollect %s failed: %s" % (wid, exc))
    if blob is None:
        return False, "重新采集仍为截断图（已重试 4 次），可能是源站文件损坏或代理链路不稳定，请稍后再试或选择删除"
    # 3) 原子替换 + 刷 mtime（飞牛缩略图按 mtime 失效）
    tmp = target + ".recollect.tmp"
    try:
        with open(tmp, "wb") as fh:
            fh.write(blob)
        os.chmod(tmp, 0o666)
        os.replace(tmp, target)
        _warm_green_cache(target)
        try:
            os.utime(target, None)
        except OSError:
            pass
    except OSError as exc:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        return False, "写入失败：%s" % exc
    # 4) 恢复下载记录（重采后该 ID 应重新登记到本目录）
    records = add_downloaded_records(os.path.dirname(target), [wid])
    _cache["ts"] = 0.0
    _GREEN_SCAN["ts"] = 0.0
    _green_cache_save()
    new_index, total = _preview_new_index(category, wid, idx)
    log("recollected broken preview: %s (%d bytes, wid=%s, records=%d)"
        % (target, len(blob), wid, records))
    return True, {"ok": True, "name": name, "wid": wid,
                  "records_added": records, "size": len(blob),
                  "new_index": new_index, "total": total}


def schedule_execv():
    """Re-exec in place: config is re-read and the PID stays valid."""
    def _restart():
        time.sleep(0.7)
        os.execv(sys.executable, [sys.executable, os.path.abspath(__file__)])
    threading.Thread(target=_restart, daemon=True).start()


_scan_errors = {}


def scan_tree(folder):
    """Return (images, errors). os.walk silently drops unreadable dirs,
    so collect the OSError explicitly instead of reporting a misleading 0."""
    found, errors = [], []

    def onerror(exc):
        errors.append(exc)

    for base, dirs, names in os.walk(folder, onerror=onerror):
        dirs[:] = [d for d in dirs if not d.startswith(".")]
        for name in names:
            if name.lower().endswith(SUPPORTED):
                found.append(os.path.join(base, name))
    if not errors:
        try:
            os.listdir(folder)
        except OSError as exc:
            errors.append(exc)
    return found, errors


def discover(root):
    """Return {category_name: [image paths]}. '' holds images at root level."""
    result = {}
    errors = {}
    try:
        entries = sorted(os.listdir(root))
    except OSError as exc:
        _scan_errors.clear()
        _scan_errors[""] = exc.strerror or str(exc)
        return result
    loose = []
    for name in entries:
        path = os.path.join(root, name)
        if name.startswith("."):
            continue
        if os.path.isdir(path):
            found, errs = scan_tree(path)
            result[name] = found
            if errs:
                errors[name] = errs[0].strerror or str(errs[0])
        elif os.path.isfile(path) and name.lower().endswith(SUPPORTED):
            loose.append(path)
    if loose:
        result[""] = loose
    _scan_errors.clear()
    _scan_errors.update(errors)
    return result


_cache = {"ts": 0.0, "root": None, "cats": {}}


def categories():
    cfg = load_config()
    root = cfg["image_root"]
    if _cache["root"] != root or time.time() - _cache["ts"] > cfg["cache_ttl"]:
        _cache["cats"] = discover(root)
        _cache["root"] = root
        _cache["ts"] = time.time()
    return _cache["cats"]


# wid -> [(path, tag)] 内存索引。tag 为分类名，None 表示压缩备份目录。
# 随 _cache 刷新自动重建：不需要额外持久化文件，也不必在采集/压缩/上传等
# 写入点维护；所有 _cache["ts"]=0 的强制刷新点都会让它跟着更新。
_wid_index = {"ts": None, "root": None, "paths": {}}


def backup_folders():
    """从压缩任务配置取所有 backup_dir（该字段在 tasks.json，不在 config.json）。"""
    folders = []
    try:
        for t in list(_tasks):
            if t.get("type") == "compress":
                folder = (t.get("cfg") or {}).get("backup_dir", "")
                if folder and folder not in folders:
                    folders.append(folder)
    except Exception:
        pass
    return folders


def wid_index():
    """返回 {wid: [(path, tag), ...]}，删除时按 ID 直接定位副本。

    缓存有效时纯字典查找，不读配置、不列目录；仅缓存失效才重建。
    """
    if (_wid_index["ts"] is None or
            _wid_index["ts"] != _cache["ts"] or
            _wid_index["root"] != _cache["root"]):
        cats = categories()
        paths = {}
        for name, plist in cats.items():
            for p in plist:
                wid = image_wid(p)
                if wid:
                    paths.setdefault(wid, []).append((p, name))
        for folder in backup_folders():
            if not os.path.isdir(folder):
                continue
            try:
                names = os.listdir(folder)
            except OSError:
                continue
            for n in names:
                p = os.path.join(folder, n)
                if not os.path.isfile(p):
                    continue
                wid = image_wid(p)
                if wid:
                    paths.setdefault(wid, []).append((p, None))
        _wid_index["paths"] = paths
        _wid_index["ts"] = _cache["ts"]
        _wid_index["root"] = _cache["root"]
    return _wid_index["paths"]


def resolve_category(name, cats):
    """Map a requested API name to a real folder name, ignoring case.

    Exact match always wins. When several folders differ only by case we
    report the ambiguity instead of silently serving the wrong one.
    Returns (canonical_name_or_None, ambiguous_names).
    """
    if name in cats:
        return name, []
    folded = {}
    for real in cats:
        if real:
            folded.setdefault(real.casefold(), []).append(real)
    matches = folded.get(name.casefold(), [])
    if len(matches) == 1:
        return matches[0], []
    return None, matches


# ---- 自定义接口：多个真实文件夹聚合成一个只读 API 名 ----
# 配置独立于 categories()：categories() 永远只反映磁盘上的真实文件夹，
# 魔术师/一致性体检/删除都基于它，因此虚拟接口绝不会被误当成目录去清理。
# 结构：{"合集名": ["真实分类1", "真实分类2"], ...}
def load_custom_apis():
    with _custom_api_lock:
        try:
            with open(CUSTOM_API_PATH, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError):
            return {}
    if not isinstance(data, dict):
        return {}
    out = {}
    for name, folders in data.items():
        if not isinstance(name, str) or not SAFE_NAME.match(name) or not folders:
            continue
        clean = [f for f in folders if isinstance(f, str) and f]
        if clean:
            out[name] = clean
    return out


def save_custom_apis(data):
    with _custom_api_lock:
        tmp = CUSTOM_API_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, ensure_ascii=False, indent=2)
        os.replace(tmp, CUSTOM_API_PATH)
        try:
            os.chmod(CUSTOM_API_PATH, 0o666)
        except OSError:
            pass


def load_custom_api_tags():
    """自定义接口的可选标签：{"接口名": "标签文本"}，独立文件兼容旧配置。"""
    with _custom_api_lock:
        try:
            with open(CUSTOM_API_TAGS_PATH, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError):
            return {}
    if not isinstance(data, dict):
        return {}
    return {k: str(v).strip() for k, v in data.items()
            if isinstance(k, str) and isinstance(v, str) and v.strip()}


def save_custom_api_tags(data):
    with _custom_api_lock:
        tmp = CUSTOM_API_TAGS_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, ensure_ascii=False, indent=2)
        os.replace(tmp, CUSTOM_API_TAGS_PATH)
        try:
            os.chmod(CUSTOM_API_TAGS_PATH, 0o666)
        except OSError:
            pass


def parse_push_interval(value):
    """解析 时:分:秒 为秒数；00:00:00=0 表示不限制；格式非法返回 None。"""
    text = (value or "").strip()
    m = re.match(r"^(\d{1,3}):(\d{1,2}):(\d{1,2})$", text)
    if not m:
        return None
    h, mi, se = (int(x) for x in m.groups())
    if mi > 59 or se > 59:
        return None
    return h * 3600 + mi * 60 + se


def format_push_interval(seconds):
    h, rem = divmod(int(seconds or 0), 3600)
    mi, se = divmod(rem, 60)
    return "%02d:%02d:%02d" % (h, mi, se)


def load_push_intervals():
    with _push_lock:
        try:
            with open(PUSH_INTERVAL_PATH, "r", encoding="utf-8") as fh:
                data = json.load(fh)
        except (OSError, ValueError):
            return {}
    if not isinstance(data, dict):
        return {}
    out = {}
    for k, v in data.items():
        if not isinstance(k, str) or not isinstance(v, str):
            continue
        sec = parse_push_interval(v)
        if sec is not None:
            out[k] = format_push_interval(sec)
    return out


def save_push_intervals(data):
    with _push_lock:
        tmp = PUSH_INTERVAL_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(data, fh, ensure_ascii=False, indent=2)
        os.replace(tmp, PUSH_INTERVAL_PATH)
        try:
            os.chmod(PUSH_INTERVAL_PATH, 0o666)
        except OSError:
            pass
        _push_cfg["mtime"] = None   # 让下次判定重载，避免同秒写入 mtime 不变


def rate_allow(client):
    """令牌桶：返回 (是否放行, 需等待秒数)。按客户端 IP 分桶，空闲桶定期清理。"""
    if not _RATE_LIMIT.get("enabled"):
        return True, 0
    rate = float(_RATE_LIMIT["rate"])
    burst = float(_RATE_LIMIT["burst"])
    now = time.time()
    with _rate_lock:
        if len(_rate_buckets) > 2048:
            for k in [k for k, v in _rate_buckets.items() if now - v[1] > 300]:
                _rate_buckets.pop(k, None)
        tokens, last = _rate_buckets.get(client, (burst, now))
        tokens = min(burst, tokens + (now - last) * rate)
        if tokens >= 1:
            _rate_buckets[client] = (tokens - 1, now)
            return True, 0
        _rate_buckets[client] = (tokens, now)
        return False, max(1, int((1 - tokens) / rate) + 1)



def rate_refund(client):
    """回放命中时归还令牌：仍需通过 rate_allow 检查（超限照旧 429），但不消耗配额。"""
    if not _RATE_LIMIT.get("enabled"):
        return
    burst = float(_RATE_LIMIT["burst"])
    now = time.time()
    with _rate_lock:
        tokens, last = _rate_buckets.get(client, (burst, now))
        _rate_buckets[client] = (min(burst, tokens + 1.0), now)


def push_interval_for(api_name, is_custom):
    """返回该接口的推送间隔秒数（0=不限）。带 mtime 缓存，避免每次请求读盘。"""
    try:
        mt = os.path.getmtime(PUSH_INTERVAL_PATH)
    except OSError:
        return 0
    with _push_lock:
        if _push_cfg["mtime"] != mt:
            _push_cfg["data"] = load_push_intervals()
            _push_cfg["mtime"] = mt
        key = ("ca:" if is_custom else "auto:") + api_name.casefold()
        return parse_push_interval(_push_cfg["data"].get(key, "00:00:00")) or 0


def push_cleanup_state(now):
    """清掉 24 小时未访问的条目，避免内存无限增长。调用方须持 _push_lock。"""
    dead = [k for k, v in _push_state.items() if now - v[0] > 86400]
    for k in dead:
        del _push_state[k]

def custom_api_name_valid(name, old=""):
    """接口名合法性：非空、路径安全、不与内部端点/真实目录/根目录冲突。

    old 为编辑时的原接口名：原名保持不变时跳过「已存在」校验，否则改名保存会被误拦。
    """
    if not isinstance(name, str) or not name.strip():
        return False, "接口名不能为空"
    name = name.strip()
    if not SAFE_NAME.match(name):
        return False, "接口名不能包含 / 或 \\，且不超过 128 个字符"
    if name.startswith("_") or name in ("index.html", "index"):
        return False, "接口名不能以下划线开头或使用保留名 index"
    cats = categories()
    canonical, ambiguous = resolve_category(name, cats)
    if canonical is not None or ambiguous:
        return False, "接口名与已有文件夹重名，请换一个"
    same_as_old = bool(old) and old.strip().casefold() == name.casefold()
    if not same_as_old:
        customs = load_custom_apis()
        for exist in customs:
            if exist.casefold() == name.casefold():
                return False, "该接口名已存在"
    return True, ""


def custom_api_pool(name, cats=None):
    """把自定义接口名解析为多个真实分类的图片合集（按路径去重）。

    Returns (paths, folders) 或 (None, None)。真实分类名不会被当自定义接口解析，
    保证普通接口行为完全不变。
    """
    cats = cats if cats is not None else categories()
    # 真实分类优先，普通接口不受影响
    canonical, _amb = resolve_category(name, cats)
    if canonical is not None:
        return None, None
    customs = load_custom_apis()
    picked = None
    for key, folders in customs.items():
        if key == name or key.casefold() == name.casefold():
            picked = (key, folders)
            break
    if not picked:
        return None, None
    _key, folders = picked
    merged, seen = [], set()
    for folder in folders:
        real, _a = resolve_category(folder, cats)
        if real is None:
            continue
        for path in cats.get(real) or []:
            ap = os.path.abspath(path)
            if ap not in seen:
                seen.add(ap)
                merged.append(path)
    return merged, folders


def preview_ordered(category):
    """预览用的 mtime-desc 序列，同时支持真实分类与自定义接口。

    Returns (ordered_paths, real_folder)。自定义接口下 real_folder 为 None，
    写操作再用 folder_of_image() 反查图片真正所在的目录。
    """
    cats = categories()
    canonical, _amb = resolve_category(category, cats)
    if canonical is not None:
        plist = cats.get(canonical) or []
        return (sorted(plist, key=lambda p: (_mtime_of(p), p), reverse=True), canonical)
    pool, _folders = custom_api_pool(category, cats)
    if pool is None:
        return [], None
    return (sorted(pool, key=lambda p: (_mtime_of(p), p), reverse=True), None)


def folder_of_image(path, cats=None):
    """反查图片真实所属分类（自定义接口下用于删除/移动的当前分类统计）。"""
    cats = cats if cats is not None else categories()
    ap = os.path.abspath(path)
    for name, plist in cats.items():
        for p in plist:
            if os.path.abspath(p) == ap:
                return name
    return ""


def root_status(cfg):
    root = cfg["image_root"]
    info = {"path": root, "exists": os.path.isdir(root), "readable": False,
            "hint": "使用默认应用共享目录"}
    if not info["exists"]:
        info["hint"] = "目录不存在，请检查路径或重新安装应用"
        return info
    try:
        with os.scandir(root) as it:
            next(it, None)
        info["readable"] = True
        info["hint"] = "可正常读取"
    except OSError as exc:
        info["hint"] = ("目录不可读（%s）→ 顶层文件夹在 设置 → 应用管理 → RanPix → 权限设置 授权；"
                        "子文件夹在 文件管理 → 详细信息 → 权限 → 高级 启用继承") % (
            exc.strerror or "权限不足")
    bad = [n for n in _scan_errors if n]
    if bad:
        info["hint"] += "；但 %d 个子目录无读取权限：%s（详见接口列表）" % (
            len(bad), "、".join("/" + n for n in sorted(bad)))
    return info


# ---------------------------------------------------------------------------
# Wallhaven collector (stage 1)
#
# Ported from the user's Wallhaven-Downloader-CN bash scripts, but using only
# the Python standard library so the fpk stays dependency-free. The API v1
# response already carries `path`, `favorites` and `file_size`, so we no
# longer need wget --spider / jq / shuf.
# ---------------------------------------------------------------------------

FETCH_DEFAULTS = {
    # api_key is global (fetch.json); kept here only for legacy task configs.
    "api_key": "",
    "target": "Wallhaven",
    "count": 24,
    "categories": "111",       # general / anime / people bitmask
    "purity": "100",           # sfw / sketchy / nsfw bitmask
    "ratios": "",              # "" = any; e.g. landscape,portrait,16x9
    "sorting": "hot",          # hot / toplist / favorites / views
    "short_edge": 0,           # >= px on the short side; 0 = any
    "start_page": 0,           # 0 = random page
    "end_page": 0,             # 0 = unlimited（实际翻页上限见 G["max_page_span"] 跨度）
    "min_favorites": 0,        # 0 = any
    "min_size_kb": 0,          # 0 = any
    "max_size_mb": 0,          # 0 = any
    "query": "",
    "clear_before": 0,         # 1 = empty the target category folder before collecting
    "max_pages": 500,          # 兼容旧字段，不再用于翻页（跨度上限见 G["max_page_span"]）
}
# Values the Wallhaven API actually honours. The three UI group names
# (wide/ultrawide/square) were never valid API params; they are now expanded
# into concrete ratios below so old tasks keep working after the UI change.
VALID_RATIOS = ("landscape", "portrait",
                "16x9", "16x10", "3x2", "4x3", "5x4",
                "21x9", "32x9", "48x9",
                "9x16", "10x16", "9x18", "1x1")
RATIO_ALIAS = {
    "wide": "16x9,16x10,3x2,4x3,5x4",
    "ultrawide": "21x9,32x9,48x9",
    "square": "1x1",                    # old "正方形" value -> real API value
}
VALID_SORTING = ("hot", "toplist", "favorites", "views")
FETCH_CONFIG_PATH = os.path.join(ETC_DIR, "fetch.json")
WH_API = "https://wallhaven.cc/api/v1/search"
WH_UA = ("Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 "
         "(KHTML, like Gecko) Chrome/120.0 Safari/537.36")

_fetch_lock = threading.Lock()
_cancel = threading.Event()
_fetch_state = {
    "running": False, "phase": "idle", "done": 0, "total": 0,
    "page": 0, "error": "", "started": 0, "finished": 0,
    "target": "", "log": [],
}


def load_fetch_config():
    cfg = dict(FETCH_DEFAULTS)
    try:
        with open(FETCH_CONFIG_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            cfg.update({k: v for k, v in data.items() if k in cfg})
    except (OSError, ValueError):
        pass
    return cfg


def save_fetch_config(cfg):
    clean = {}
    for key, default in FETCH_DEFAULTS.items():
        clean[key] = cfg.get(key, default)
    with open(FETCH_CONFIG_PATH, "w", encoding="utf-8") as fh:
        json.dump(clean, fh, ensure_ascii=False, indent=2)
    try:
        os.chmod(FETCH_CONFIG_PATH, 0o600)
    except OSError:
        pass


def fetch_valid(cfg):
    """Validate and coerce a user-submitted collector config."""
    out = dict(FETCH_DEFAULTS)
    out["api_key"] = str(cfg.get("api_key") or "").strip()
    target = str(cfg.get("target") or "").strip()
    if not target or not SAFE_NAME.match(target) or ".." in target or target.startswith("."):
        return None, "目标分类名不合法（不能含 / \\ 或以 . 开头）"
    out["target"] = target
    for key, lo, hi in (("count", 1, 480), ("min_favorites", 0, 100000),
                        ("min_size_kb", 0, 102400), ("max_size_mb", 0, 2000),
                        ("max_pages", 1, 500), ("short_edge", 0, 10000),
                        ("start_page", 0, 500), ("end_page", 0, 500)):
        raw = cfg.get(key)
        try:
            val = int(raw) if raw not in (None, "") else out[key]
        except (TypeError, ValueError):
            return None, "%s 必须是数字" % key
        if not lo <= val <= hi:
            return None, "%s 需在 %d-%d 之间" % (key, lo, hi)
        out[key] = val
    if out["start_page"] and out["end_page"] and out["start_page"] > out["end_page"]:
        return None, "起始页码不能大于结束页码"
    if (out["max_size_mb"] and out["min_size_kb"]
            and out["max_size_mb"] * 1024 <= out["min_size_kb"]):
        return None, "文件大小上限必须大于下限"
    for key in ("categories", "purity"):
        val = str(cfg.get(key) or out[key])
        if len(val) != 3 or any(c not in "01" for c in val) or "1" not in val:
            return None, "%s 至少启用一项（3 位 0/1 组合）" % key
        out[key] = val
    ratios = [x.strip().lower() for x in str(cfg.get("ratios") or "").split(",")]
    expanded = []
    for r in ratios:
        if not r:
            continue
        # Migrate legacy UI group names to concrete API ratios.
        for part in RATIO_ALIAS.get(r, r).split(","):
            if part and part not in expanded:
                expanded.append(part)
    for r in expanded:
        if r not in VALID_RATIOS:
            return None, "比例不支持：%s" % r
    out["ratios"] = ",".join(expanded)
    sorting = str(cfg.get("sorting") or out["sorting"]).strip().lower()
    if sorting not in VALID_SORTING:
        return None, "排序方式不支持（可用：热门/最近一周/收藏量/浏览量）"
    out["sorting"] = sorting
    out["query"] = str(cfg.get("query") or "").strip()[:120]
    out["clear_before"] = 1 if str(cfg.get("clear_before") or "").strip().lower() \
        in ("1", "true", "on", "yes") else 0
    return out, ""


def apply_global_key(cfg):
    """Use the global API key; without one, Wallhaven only serves SFW content.

    This is the single enforcement point for the table's rule
    "API Key 留空则仅下载 SFW": sketchy/NSFW purity is silently collapsed to
    SFW at save time and again just before a job runs, so an old task can
    never download NSFW after the key is cleared.
    """
    key = ""
    try:
        with open(FETCH_CONFIG_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        if isinstance(data, dict):
            key = str(data.get("api_key") or "").strip()
    except (OSError, ValueError):
        pass
    cfg["api_key"] = key
    if not key:
        cfg["purity"] = "100"
    return cfg


# ---------------------------------------------------------------------------
# Image compression task config. Reuses the same task/scheduler/worker as the
# Wallhaven collector; only the job body differs (compress_images below).
# All paths are absolute and configurable because the app user may not have
# access to the paths hard-coded in the original compress.sh.
# ---------------------------------------------------------------------------
COMPRESS_DEFAULTS = {
    "src_dir": "/vol2/1000/Media/Wallhaven",          # images to compress (this dir only)
    "backup_dir": "/vol2/1000/Media/Image/Wall-Backup",  # original full-quality copies
    "max_height": 2160,        # resize short-edge ceiling (kept key name for compatibility); 0 = no resize
    "max_size_mb": 5,          # file size ceiling in MB; 0 = no size compression
    "q_max": 98,               # highest JPEG quality while shrinking size
    "q_min": 85,               # lowest JPEG quality (detail floor)
    "to_jpg": 1,               # convert non-JPG formats to JPG
    "recursive": 0,            # 1 = include subdirectories
    "full_backup": 0,          # 1 = back up every image (not just ones needing compression)
    "dedup_backup": 0,         # 1 = skip backing up images whose id already exists in any gallery
}
COMPRESS_FORMATS = (".jpg", ".jpeg", ".png", ".bmp", ".tiff")
_COMPRESS_TOOLS = None        # lazily detected: ffmpeg / ffprobe (system bundled)


def compress_valid(cfg):
    """Validate and coerce a user-submitted compression config."""
    out = dict(COMPRESS_DEFAULTS)
    raw = os.path.normpath(str(cfg.get("src_dir") or "").strip())
    if not raw or not os.path.isabs(raw):
        return None, "源目录 必须是绝对路径"
    if raw in FORBIDDEN_ROOTS or raw.startswith("/etc/") or raw.startswith("/proc/"):
        return None, "出于安全考虑，不允许使用系统目录作为源目录"
    out["src_dir"] = raw
    braw = str(cfg.get("backup_dir") or "").strip()
    if braw:
        braw = os.path.normpath(braw)
        if not os.path.isabs(braw):
            return None, "备份目录 必须是绝对路径"
        if braw in FORBIDDEN_ROOTS or braw.startswith("/etc/") or braw.startswith("/proc/"):
            return None, "出于安全考虑，不允许使用系统目录作为备份目录"
    out["backup_dir"] = braw   # 空 = 不备份
    for key, lo, hi in (("max_height", 0, 20000), ("max_size_mb", 0, 2000),
                        ("q_max", 1, 100), ("q_min", 1, 100)):
        raw = cfg.get(key)
        try:
            val = int(raw) if raw not in (None, "") else out[key]
        except (TypeError, ValueError):
            return None, "%s 必须是数字" % key
        if not lo <= val <= hi:
            return None, "%s 需在 %d-%d 之间" % (key, lo, hi)
        out[key] = val
    if out["q_min"] > out["q_max"]:
        return None, "质量下限不能高于上限"
    for key in ("to_jpg", "recursive", "full_backup", "dedup_backup"):
        out[key] = 1 if str(cfg.get(key, out[key])).strip() in ("1", "true", "on", "yes") else 0
    if out["full_backup"] and out["dedup_backup"]:
        return None, "全量备份和去重备份只能二选一"
    return out, ""


def compress_tools():
    """Return (ffmpeg, ffprobe) paths; cached. Both ship with fnOS mediasrv."""
    global _COMPRESS_TOOLS
    if _COMPRESS_TOOLS is None:
        import shutil as _sh
        _COMPRESS_TOOLS = (_sh.which("ffmpeg"), _sh.which("ffprobe"))
    return _COMPRESS_TOOLS


def _imq_to_qscale(q):
    """Map ImageMagick-style quality (1-100) to ffmpeg mjpeg -q:v (2-31).

    Measured on fnOS ffmpeg 8.1: the IJG quality ffmpeg produces tracks
    ``100 - qscale * 3.5`` closely, so the inverse gives an equivalent
    visual quality. Lower qscale = higher quality.
    """
    try:
        q = int(q)
    except (TypeError, ValueError):
        q = 85
    return max(2, min(31, int(round((100 - q) / 3.5))))


def _ffmpeg_decode_argv(ffmpeg, src):
    """ffmpeg argv prefix that decodes one frame of any supported image."""
    return [ffmpeg, "-v", "error", "-y", "-i", src, "-frames:v", "1"]


class _FetchCancelled(Exception):
    """Raised inside a blocking network read when the task is cancelled."""


def wh_request(url, api_key="", timeout=60, ctx=None):
    """Fetch bytes from wallhaven.

    When ctx is provided, read in small chunks and check cancellation between
    chunks, so a long download can be stopped promptly instead of blocking in
    one resp.read() until the full socket timeout (which made "stop" look dead).
    The active response is also published on ctx.rt so the stop handler can
    close it and abort a socket that has stalled mid-read.
    """
    headers = {"User-Agent": WH_UA, "Accept": "application/json, image/*"}
    if api_key:
        headers["X-API-Key"] = api_key
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        if ctx is None:
            return resp.read()
        rt = getattr(ctx, "rt", None)
        if rt is not None:
            with _tasks_lock:
                rt["_resp"] = resp
        try:
            parts = []
            while True:
                if ctx.cancelled():
                    raise _FetchCancelled()
                part = resp.read(65536)
                if not part:
                    break
                parts.append(part)
            return b"".join(parts)
        finally:
            if rt is not None:
                with _tasks_lock:
                    rt.pop("_resp", None)


# 采集下载：代理断流重试
_WH_DL_RETRY_DELAYS = (2, 4, 8)   # 失败后等待 2/4/8 秒再重试（共最多 4 次尝试）


class _TruncatedDownload(Exception):
    """多次重试后图片仍不完整（长度不符或缺容器结束标记）。"""
    def __init__(self, name, size, detail=""):
        self.name, self.size, self.detail = name, size, detail
        super().__init__("%s（%d 字节，%s）" % (name, size, detail or "不完整"))


def wh_download_verified(url, api_key, name, timeout=90, ctx=None, note=None):
    """下载一张图片，逐次校验 Content-Length 与容器尾标记，断流则 Range 续传。

    - 响应声明 Content-Length 且实际字节更少 → 判为代理断流，不写库；
    - 下次带 Range: bytes=N- 请求剩余部分（服务端 206 且起点匹配才拼接；
      若服务端忽略 Range 直接回 200，则丢弃旧数据整张重下）；
    - 等待走 ctx.wait，可被「停止任务」立即打断；
    - 重试耗尽抛 _TruncatedDownload，交给上层按 wid 跳过。
    """
    headers = {"User-Agent": WH_UA, "Accept": "image/*,*/*"}
    if api_key:
        headers["X-API-Key"] = api_key
    buf = bytearray()
    last_detail = ""
    rt = getattr(ctx, "rt", None) if ctx is not None else None
    for attempt in range(len(_WH_DL_RETRY_DELAYS) + 1):
        if ctx is not None and ctx.cancelled():
            raise _FetchCancelled()
        req_headers = dict(headers)
        resume_from = len(buf) if buf else 0
        if resume_from:
            req_headers["Range"] = "bytes=%d-" % resume_from
        req = urllib.request.Request(url, headers=req_headers)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as resp:
                if rt is not None:
                    with _tasks_lock:
                        rt["_resp"] = resp
                try:
                    status = int(getattr(resp, "status", 200) or 200)
                    try:
                        cl = int(resp.headers.get("Content-Length") or 0)
                    except (TypeError, ValueError):
                        cl = 0
                    part = bytearray()
                    while True:
                        if ctx is not None and ctx.cancelled():
                            raise _FetchCancelled()
                        chunk = resp.read(65536)
                        if not chunk:
                            break
                        part.extend(chunk)
                    if status == 206 and resume_from:
                        cr = resp.headers.get("Content-Range") or ""
                        m = re.match(r"bytes\s+(\d+)-", cr)
                        start = int(m.group(1)) if m else -1
                        if start == resume_from:
                            buf.extend(part)          # 续传成功：接在旧数据后
                        else:
                            buf = bytearray(part)     # 起点不符：整张重来
                    else:
                        buf = bytearray(part)         # 200：以本次为准
                    blob = bytes(buf)
                    # 206 的 Content-Length 只描述本段，200 的描述整张
                    got = len(part) if (status == 206 and resume_from) else len(blob)
                    if cl and got < cl:
                        last_detail = "收到 %d/%d 字节（代理断流）" % (got, cl)
                    elif not _image_intact(blob, name):
                        last_detail = "缺容器结束标记"
                    else:
                        return blob
                finally:
                    if rt is not None:
                        with _tasks_lock:
                            rt.pop("_resp", None)
        except _FetchCancelled:
            raise
        except (urllib.error.URLError, TimeoutError, socket.timeout,
                http.client.IncompleteRead, OSError) as exc:
            try:
                last_detail = "%s: %s" % (type(exc).__name__, str(exc)[:80])
            except Exception:
                last_detail = type(exc).__name__
        if attempt < len(_WH_DL_RETRY_DELAYS):
            delay = _WH_DL_RETRY_DELAYS[attempt]
            if note:
                try:
                    note("图片 %s 下载不完整（%s），%d 秒后重试（%d/%d）"
                         % (name, last_detail, delay, attempt + 1,
                            len(_WH_DL_RETRY_DELAYS)))
                except Exception:
                    pass
            if ctx is not None:
                if ctx.wait(delay):
                    raise _FetchCancelled()
            else:
                time.sleep(delay)
    raise _TruncatedDownload(name, len(buf), last_detail)


def wh_search(page, cfg, ctx=None):
    params = {
        "page": page,
        "categories": cfg["categories"],
        "purity": cfg["purity"],
        "sorting": cfg["sorting"],
    }
    # "hot" is an intrinsic ranking; the API rejects `order` for it.
    if cfg["sorting"] != "hot":
        params["order"] = "desc"
    if cfg["sorting"] == "toplist":
        params["topRange"] = "1w"        # 最近一周 Toplist-LastWeek
    if cfg.get("short_edge"):
        # Wallhaven's atleast is a min width x min height. Using PxP is the
        # exact way to require "短边 ≥ P" without knowing each image's ratio.
        n = int(cfg["short_edge"])
        params["atleast"] = "%dx%d" % (n, n)
    if cfg.get("ratios"):
        params["ratios"] = cfg["ratios"]
    if cfg.get("query"):
        params["q"] = cfg["query"]
    raw = wh_request(WH_API + "?" + urlencode(params), cfg["api_key"], ctx=ctx)
    return json.loads(raw.decode("utf-8"))


def wh_fetch_image(item, cfg, ctx=None):
    """Download the full-size original only; never fall back to thumbnails.

    Wallhaven's API exposes two CDN sets: the original at w.wallhaven.cc
    (full resolution, matching the atleast/ratio filters) and thumbnails at
    th.wallhaven.cc (thumbs.original is ~300px, thumbs.large ~430px). A past
    fallback silently saved those thumbnails when the original CDN failed,
    producing tiny tens-of-KB files far below the configured minimum size.
    Fetching the original is now mandatory: on failure this raises and the
    caller skips the image instead of degrading quality.

    Returns (blob, filename, "原图") or raises the download error.
    """
    full = item.get("path") or ""
    if not full:
        raise ValueError("API 未返回原图地址")
    name = os.path.basename(unquote(urlparse(full).path))
    ext = os.path.splitext(name)[1].lower()
    if ext not in SUPPORTED or not SAFE_NAME.match(name):
        raise ValueError("原图文件名不合法：%s" % name)
    return wh_download_verified(full, cfg["api_key"], name, timeout=90, ctx=ctx,
                                note=getattr(ctx, "note", None)), name, "原图"


def _fetch_note(text, limit=80):
    """Append one line to the in-memory task log (also written by log())."""
    with _fetch_lock:
        lines = _fetch_state["log"]
        lines.append(text)
        if len(lines) > limit:
            del lines[:len(lines) - limit]
    log("fetch: " + text)


def _fetch_set(**kw):
    with _fetch_lock:
        _fetch_state.update(kw)


def _fetch_fail(message, ctx=None):
    """Finalise a job that failed before the main loop started."""
    note = getattr(ctx, "note", None) or _fetch_note
    setst = getattr(ctx, "set", None) or _fetch_set
    note("采集失败：" + message)
    setst(running=False, finished=time.time(), phase="error", error=message)


# ---- 采集熔断阈值（集中管理，便于按实际网络环境调整）----
_FETCH_GUARDS = {
    "max_dl_fail": 24,          # 连续下载失败（HTTP/业务错误）
    "max_net_err": 10,          # 连续网络异常/超时（含搜索与下载）
    "max_429_streak": 5,        # 连续限流冷却次数
    "max_idle_pages": 20,       # 连续 N 页零新增 → 软/硬结束
    "max_runtime_sec": 60 * 60, # 单任务最长运行 60 分钟
    "max_total_images": 480,    # 单次任务最多采集 480 张（任务 count 上限同步为 480）
    "max_page_span": 100,       # 单次任务翻页跨度：从起始页起最多翻 100 页
    "min_free_mb": 512,         # 磁盘可用空间下限（MB）
}


class _FetchHalt(Exception):
    """采集熔断：由 trip() 抛出，携带原因交给共享 finally 收尾。"""


def _disk_free_mb(path):
    """返回 path 所在盘的可用 MB；不支持时返回 None（Windows 本地跳过检查）。"""
    try:
        st = os.statvfs(path)
        return (st.f_bavail * st.f_frsize) / (1024.0 * 1024.0)
    except (AttributeError, OSError):
        return None


class _LegacyFetchCtx:
    """Adapter so wh_collect can drive the old global single-shot state."""
    def set(self, **kw):
        _fetch_set(**kw)

    def note(self, text):
        _fetch_note(text)

    def cancelled(self):
        return _cancel.is_set()

    def wait(self, sec):
        return _cancel.wait(sec)


_WH_PROBE_RETRY_DELAYS = (2, 4)   # 首次探测重试间隔：2s、4s（共 3 次尝试）
_WH_PROBE_TRANSIENT = (
    urllib.error.URLError,          # 含连接失败 / DNS / 代理异常
    TimeoutError, socket.timeout,   # 超时
    http.client.IncompleteRead,     # 响应被中途掐断：IncompleteRead
    ValueError,                     # JSON 解析失败（响应截断/HTML 错误页）
)


def wh_search_probe(cfg, ctx=None):
    """首次探测专用：只重试瞬时网络/解析异常，HTTPError（401/403/429）原样抛出。

    重试等待走 ctx.wait，因此停止任务能立即打断；重试耗尽后把最后一次异常抛给
    wh_collect 原有异常处理逻辑，不改变现有错误文案与收尾流程。
    """
    ctx = ctx or _LegacyFetchCtx()
    last_exc = None
    for attempt in range(len(_WH_PROBE_RETRY_DELAYS) + 1):
        try:
            return wh_search(1, cfg, ctx)
        except (urllib.error.HTTPError, _FetchCancelled):
            raise
        except _WH_PROBE_TRANSIENT as exc:
            last_exc = exc
            if attempt >= len(_WH_PROBE_RETRY_DELAYS):
                break
            delay = _WH_PROBE_RETRY_DELAYS[attempt]
            try:
                detail = str(exc)[:80]
            except Exception:
                detail = ""          # 个别异常 str() 本身可能抛错（如 IncompleteRead）
            ctx.note("访问 wallhaven API 异常（%s：%s），%d 秒后重试（%d/%d）"
                     % (type(exc).__name__, detail, delay,
                        attempt + 1, len(_WH_PROBE_RETRY_DELAYS)))
            if ctx.wait(delay):
                raise _FetchCancelled()
    raise last_exc


def wh_collect(cfg, ctx=None):
    """Run one collection job. ctx may be a task-specific context providing
    set/note/cancelled/wait; defaults to the legacy global single-shot state."""
    ctx = ctx or _LegacyFetchCtx()
    setst, note = ctx.set, ctx.note
    root = load_config()["image_root"]
    dest = os.path.join(root, cfg["target"])
    try:
        os.makedirs(dest, exist_ok=True)
    except OSError as exc:
        _fetch_fail("无法创建目录 %s：%s" % (dest, exc), ctx)
        return
    if not os.access(dest, os.W_OK):
        _fetch_fail("目录不可写：%s。请到 文件管理 → 详细信息 → 权限 中给应用用户写入权限" % dest, ctx)
        return

    # Optional: empty the target category folder before this run. Only plain
    # files directly inside `dest` are removed (never subdirectories), so the
    # category stays intact. imageid.list.txt is a plain file and is removed too,
    # giving this run a clean seen-set; the global blacklist is untouched.
    if cfg.get("clear_before"):
        removed = 0
        try:
            for entry in os.listdir(dest):
                path = os.path.join(dest, entry)
                if os.path.isfile(path) or os.path.islink(path):
                    os.unlink(path)
                    removed += 1
        except OSError as exc:
            _fetch_fail("清空目标目录失败：%s" % exc, ctx)
            return
        note("开始前已清空目标分类文件夹（删除 %d 个文件）" % removed)

    state_file = imageid_list_path(dest)
    seen = set()
    truncated_wids = set()      # 本任务内多次重试仍下载不完整的 wid，后续页直接跳过
    try:
        with open(state_file, "r", encoding="utf-8") as fh:
            seen = {line.strip().lower() for line in fh if line.strip()}
    except OSError:
        pass
    # Global deletion blacklist: images removed in the preview are recorded by
    # wallhaven id here and must be skipped by every task, in any category.
    blacklist = load_blacklist()
    skipped_blacklist = [0]

    G = _FETCH_GUARDS
    halt = [None]                       # (reason, soft) —— 熔断原因；soft=True 记为正常结束
    def trip(reason, soft=False):
        if halt[0] is None:
            halt[0] = (reason, soft)
            note("自动停止：" + reason)

    setst(target=dest, done=0, total=cfg["count"], page=0, error="")
    rng = "随机起始页"
    if cfg["start_page"]:
        rng = "第 %d 页起" % cfg["start_page"]
    if cfg["end_page"]:
        rng += " 至第 %d 页" % cfg["end_page"]
    note("开始采集 → %s（目标 %d 张，%s，按接口顺序下载）" % (dest, cfg["count"], rng))

    # 磁盘空间不足在进入主循环前就熔断，避免半途写入失败留下残片
    free = _disk_free_mb(dest)
    if free is not None and free < G["min_free_mb"]:
        _fetch_fail("磁盘可用空间不足（剩余 %.0f MB，低于 %d MB 阈值）"
                    % (free, G["min_free_mb"]), ctx)
        return

    try:
        first = wh_search_probe(cfg, ctx)
        # API 返回 200 但结构异常（无 data / meta 不是对象）时熔断，避免空转翻页
        if not isinstance(first, dict) or not isinstance(first.get("data"), list):
            trip("API 返回结构异常（缺少 data 列表），请检查接口或 API Key")
            raise _FetchHalt()
        last = int((first.get("meta") or {}).get("last_page") or 1)
    except _FetchCancelled:
        # Stop pressed during the first probe: fall through to the shared
        # finish below so the task is finalised as cancelled, not failed.
        setst(running=False, finished=time.time(), phase="cancelled", error="")
        note("采集已停止")
        return
    except _FetchHalt:
        _fetch_fail(halt[0][0], ctx)
        return
    except urllib.error.HTTPError as exc:
        if exc.code == 401:
            _fetch_fail("API 鉴权失败（HTTP 401），请检查 Wallhaven API Key", ctx)
        elif exc.code in (403, 429):
            note("HTTP %d：可能被限流或临时拦截，冷却 30 秒后重试（请稍后再试）" % exc.code)
            if ctx.wait(30):
                setst(running=False, finished=time.time(), phase="cancelled", error="")
                note("采集已停止")
                return
            try:
                first = wh_search_probe(cfg, ctx)
                if not isinstance(first, dict) or not isinstance(first.get("data"), list):
                    trip("API 返回结构异常（缺少 data 列表），请检查接口或 API Key")
                    raise _FetchHalt()
                last = int((first.get("meta") or {}).get("last_page") or 1)
            except urllib.error.HTTPError as exc2:
                if exc2.code == 401:
                    _fetch_fail("API 鉴权失败（HTTP 401），请检查 Wallhaven API Key", ctx)
                else:
                    _fetch_fail("HTTP %d：访问被拒绝或触发限流，请稍后再试" % exc2.code, ctx)
            except _FetchCancelled:
                setst(running=False, finished=time.time(), phase="cancelled", error="")
                note("采集已停止")
            except _FetchHalt:
                _fetch_fail(halt[0][0], ctx)
            except Exception as exc2:
                _fetch_fail("访问 wallhaven API 失败：%s" % exc2, ctx)
        else:
            _fetch_fail("访问 wallhaven API 失败：HTTP %d" % exc.code, ctx)
        return
    except Exception as exc:
        # 网络层异常：重试耗尽仍失败（或 429 等 HTTP 错误），报错结束
        _fetch_fail("访问 wallhaven API 失败：%s" % exc, ctx)
        return
    if cfg["end_page"]:
        last = min(last, cfg["end_page"])
    last = max(1, last)
    span = G["max_page_span"]
    # 起始页 0 = 在 1..last 内随机选起点，从那里顺序翻；翻到 last 后回绕到 1
    # 继续翻到起点前一页（即覆盖 1..last 一圈），张数达标即停；最多翻 span 页。
    # 起始页非 0 = 从该页线性顺序翻到 min(last, 起点+span-1)，不回绕。
    wrap = cfg["start_page"] == 0
    first_page = random.randint(1, last) if wrap else cfg["start_page"]
    if first_page > last:
        note("起始页 %d 超出可用范围，改从第 %d 页开始" % (first_page, last))
        first_page = last
    first_page = max(1, first_page)
    if wrap:
        # 环形一圈 = last 页；单次最多翻 span 页，两者取小
        page_cap = min(last, span)
        note("随机起点第 %d 页，在 1-%d 页内环形顺序翻，单次最多翻 %d 页"
             % (first_page, last, page_cap))
    else:
        if last > first_page + span - 1:
            note("单次翻页跨度上限 %d 页，翻页范围缩减到第 %d 页"
                 % (span, first_page + span - 1))
            last = first_page + span - 1
        page_cap = 0                    # 线性模式仍用 next_page <= last 终止
        note("起始第 %d 页，翻页范围 %d-%d（单次最多翻 %d 页）"
             % (first_page, first_page, last, span))

    min_size = cfg["min_size_kb"] * 1024
    max_size = cfg["max_size_mb"] * 1024 * 1024 if cfg["max_size_mb"] else float("inf")
    done = 0
    next_page = first_page
    pages_visited = 0           # 已翻页数（环形模式用于 span 上限与防重复一圈）
    rate_limited = 0
    dl_fail = 0                 # 连续下载失败（业务/HTTP 非鉴权）
    net_err = 0                 # 连续网络异常（timeout / URLError）
    idle_pages = 0              # 连续零新增页数
    skipped_this_page = 0       # 本页因黑名单/已存在被跳过的数量
    page_added = 0              # 本页实际下载数
    started = time.time()

    def advance_page(cur):
        """推进到下一页；环形模式到 last 后回绕到 1，并累计已翻页数。"""
        nonlocal pages_visited
        nxt = cur + 1
        if wrap:
            pages_visited += 1
            if nxt > last:
                nxt = 1
        return nxt

    try:
        while (done < cfg["count"] and not ctx.cancelled()
               and (pages_visited < page_cap if wrap else next_page <= last)):
            # 单次任务总张数硬上限（soft 结束，不算失败）
            if done >= G["max_total_images"]:
                trip("已达单次任务总张数上限 %d 张，自动结束" % G["max_total_images"], soft=True)
                raise _FetchHalt()
            # 总时长上限：防慢速拖拽式网络异常
            if time.time() - started > G["max_runtime_sec"]:
                trip("任务运行超过 %d 分钟，自动停止"
                     % (G["max_runtime_sec"] // 60))
                raise _FetchHalt()
            # 磁盘空间：每页检查一次
            free = _disk_free_mb(dest)
            if free is not None and free < G["min_free_mb"]:
                trip("磁盘可用空间不足（剩余 %.0f MB）" % free)
                raise _FetchHalt()
            # 连续零新增页：区分「黑名单命中过多（软结束）」与「筛选过严（硬停）」
            if idle_pages >= G["max_idle_pages"]:
                if skipped_this_page > 0 or skipped_blacklist[0] > 0:
                    trip("连续 %d 页无新增，黑名单/已存在命中过多，可能已采干净"
                         % idle_pages, soft=True)
                else:
                    trip("连续 %d 页无新增，筛选条件可能过严" % idle_pages)
                raise _FetchHalt()

            page = next_page
            setst(page=page)
            note("抓取第 %d 页…" % page)
            skipped_this_page = 0
            page_added = 0
            try:
                data = wh_search(page, cfg, ctx)
                rate_limited = 0
                net_err = 0                     # 成功一次即清零连续网络异常
            except _FetchCancelled:
                raise                          # let the outer finally finalise
            except _FetchHalt:
                raise
            except urllib.error.HTTPError as exc:
                if exc.code == 401:
                    trip("API 鉴权失败（HTTP 401），请检查 Wallhaven API Key")
                    raise _FetchHalt()
                if exc.code in (403, 429):
                    rate_limited += 1
                    note("HTTP %d：可能被限流或临时拦截，冷却 30 秒（第 %d 次）" % (exc.code, rate_limited))
                    if ctx.wait(30) or rate_limited >= G["max_429_streak"]:
                        if rate_limited >= G["max_429_streak"]:
                            trip("连续 %d 次被拒绝或限流，请稍后再试" % rate_limited)
                            raise _FetchHalt()
                        break
                    continue                   # keep next_page: retry same page
                # 搜索失败（非鉴权/非限流）：计入网络异常，累计到阈值熔断
                net_err += 1
                note("第 %d 页请求失败 HTTP %s（连续 %d 次）" % (page, exc.code, net_err))
                if net_err >= G["max_net_err"]:
                    trip("连续 %d 次请求异常，网络或接口不稳定" % net_err)
                    raise _FetchHalt()
                next_page = advance_page(page)
                continue
            except Exception as exc:
                net_err += 1
                note("第 %d 页请求失败 %s（连续 %d 次）" % (page, exc, net_err))
                if net_err >= G["max_net_err"]:
                    trip("连续 %d 次请求异常，网络或接口不稳定" % net_err)
                    raise _FetchHalt()
                next_page = advance_page(page)
                continue
            next_page = advance_page(page)

            # Keep the API's order: "start at page 5" means page 5's first
            # image first. Previously random.shuffle() broke this guarantee.
            items = list(data.get("data") or [])
            if not items:
                idle_pages += 1
            for it in items:
                if done >= cfg["count"] or ctx.cancelled():
                    break
                fav = it.get("favorites") or 0
                if fav < cfg["min_favorites"]:
                    continue
                size = it.get("file_size") or 0
                if size and not min_size <= size <= max_size:
                    continue
                wid = it.get("id") or ""
                wl = wid.strip().lower()
                if not wl or wl in seen or wl in blacklist or wl in truncated_wids:
                    if wl in blacklist:
                        skipped_blacklist[0] += 1
                    skipped_this_page += 1
                    continue

                tmp = ""
                try:
                    # 第一段：网络下载（只这里抛网络异常）
                    try:
                        blob, name, label = wh_fetch_image(it, cfg, ctx)
                    except _FetchCancelled:
                        raise
                    except urllib.error.HTTPError as exc:
                        if exc.code == 401:
                            trip("API 鉴权失败（HTTP 401），请检查 Wallhaven API Key")
                            raise _FetchHalt()
                        if exc.code in (403, 429) and not ctx.wait(30):
                            note("下载遇到 HTTP %d，可能限流或临时拦截，已等待 30 秒" % exc.code)
                        raise                    # 交给外层按下载失败计数
                    except (urllib.error.URLError, TimeoutError, socket.timeout) as exc:
                        net_err += 1
                        note("网络异常 %s（连续 %d 次）：%s" % (wid, net_err, exc))
                        if net_err >= G["max_net_err"]:
                            trip("连续 %d 次网络异常，自动停止" % net_err)
                            raise _FetchHalt()
                        dl_fail += 1
                        if dl_fail >= G["max_dl_fail"]:
                            trip("连续 %d 次下载失败，自动停止" % dl_fail)
                            raise _FetchHalt()
                        continue
                    net_err = 0                 # 下载成功即清零网络异常

                    # Only originals are downloaded now; guard against a
                    # truncated/placeholder response slipping into the library.
                    if len(blob) > max_size or len(blob) < 2048:
                        note("跳过 %s（实际 %d 字节不符）" % (name, len(blob)))
                        continue
                    if not _image_intact(blob, name):
                        note("跳过 %s（图片数据不完整/下载被截断，稍后重试）" % name)
                        dl_fail += 1
                        if dl_fail >= G["max_dl_fail"]:
                            trip("连续 %d 次下载到不完整图片，自动停止" % dl_fail)
                            raise _FetchHalt()
                        continue
                    if os.path.exists(os.path.join(dest, name)):
                        seen.add(wid)
                        skipped_this_page += 1
                        continue

                    # 第二段：非网络写入失败（磁盘满/权限）→ 立即熔断
                    tmp = os.path.join(dest, "." + name + ".part")
                    try:
                        with open(tmp, "wb") as fh:
                            fh.write(blob)
                        os.replace(tmp, os.path.join(dest, name))
                        _warm_green_cache(os.path.join(dest, name))
                    except OSError as exc:
                        trip("写入图片失败（磁盘/权限）：%s" % exc)
                        raise _FetchHalt()
                    dl_fail = 0                 # 成功落盘即清零连续失败
                except _FetchCancelled:
                    raise                      # let the outer finally finalise
                except _FetchHalt:
                    raise
                except _TruncatedDownload as exc:
                    truncated_wids.add(wl)
                    dl_fail += 1
                    note("跳过 %s（多次重试仍不完整：%s）" % (wid, exc))
                    if dl_fail >= G["max_dl_fail"]:
                        trip("连续 %d 次下载失败，自动停止" % dl_fail)
                        raise _FetchHalt()
                    continue
                except urllib.error.HTTPError as exc:
                    note("下载失败 %s：HTTP %s" % (wid, exc.code))
                    dl_fail += 1
                    if dl_fail >= G["max_dl_fail"]:
                        trip("连续 %d 次下载失败，自动停止" % dl_fail)
                        raise _FetchHalt()
                    continue
                except Exception as exc:
                    dl_fail += 1
                    note("下载失败 %s：%s（连续 %d 次）" % (wid, exc, dl_fail))
                    if dl_fail >= G["max_dl_fail"]:
                        trip("连续 %d 次下载失败，自动停止" % dl_fail)
                        raise _FetchHalt()
                    continue
                finally:
                    if tmp:
                        try:
                            if os.path.exists(tmp):
                                os.unlink(tmp)
                        except OSError:
                            pass
                seen.add(wl)
                try:
                    with open(state_file, "a", encoding="utf-8") as fh:
                        fh.write(wid + "\n")
                except OSError:
                    pass
                done += 1
                page_added += 1
                setst(done=done)
                note("已下载 %d/%d：%s（%s，%d KB，收藏 %s）"
                            % (done, cfg["count"], name, label, len(blob) // 1024, fav))
            # 本页零新增：累计连续页数
            if page_added == 0:
                idle_pages += 1
            else:
                idle_pages = 0
    except _FetchHalt:
        pass                                # halt 已记录原因，统一在 finally 收尾
    except Exception as exc:
        # 未预期的写入/IO 异常（非网络）：作为硬失败，不当成普通下载跳过
        trip("采集过程异常：%s" % exc)
    finally:
        _cache["ts"] = 0.0
        cancelled = ctx.cancelled()
        reason, soft = halt[0] if halt[0] else ("", False)
        if cancelled:
            phase, err = "cancelled", ""
        elif reason:
            phase = "done" if soft else "error"
            err = "" if soft else reason
        else:
            phase = "done"
            err = "" if done else "没有找到符合条件的图片，可放宽筛选条件"
        setst(running=False, finished=time.time(), phase=phase, error=err)
        extra = ("；黑名单跳过 %d 张" % skipped_blacklist[0]) if skipped_blacklist[0] else ""
        tail = ("（%s）" % reason) if reason else ""
        note("采集结束，共 %d 张%s%s；接口列表已刷新" % (done, extra, tail))


def _run_tool(argv, timeout=180, ctx=None):
    """Run an image tool; return (ok, stdout). Raises _FetchCancelled on stop.

    The live Popen handle is exposed on ctx.rt['_proc'] so the stop endpoint
    can terminate it immediately instead of waiting out the subprocess timeout.
    """
    rt = getattr(ctx, "rt", None) if ctx is not None else None
    try:
        p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except OSError as exc:
        return False, str(exc)
    if rt is not None:
        with _tasks_lock:
            rt["_proc"] = p
    try:
        try:
            out, _err = p.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                p.kill()
            except Exception:
                pass
            try:
                out, _err = p.communicate()
            except Exception:
                out, _err = b"", b""
            if ctx is not None and ctx.cancelled():
                raise _FetchCancelled()
            return False, "timeout"
    finally:
        if rt is not None:
            with _tasks_lock:
                if rt.get("_proc") is p:
                    rt.pop("_proc", None)
    if ctx is not None and ctx.cancelled():
        raise _FetchCancelled()
    return p.returncode == 0, (out or b"").decode("utf-8", "replace").strip()


def _img_dims(ffprobe, path, ctx=None):
    """Return (width, height) via ffprobe; (0, 0) when unreadable."""
    ok, out = _run_tool([ffprobe, "-v", "error", "-select_streams", "v:0",
                         "-show_entries", "stream=width,height",
                         "-of", "csv=p=0", path], timeout=30, ctx=ctx)
    if not ok:
        return 0, 0
    try:
        parts = (out or "").splitlines()[0].strip().split(",")
        return int(parts[0]), int(parts[1])
    except (ValueError, IndexError):
        return 0, 0


def _img_height(ffprobe, path):
    return _img_dims(ffprobe, path)[1]


def _image_intact(data, name):
    """Reject truncated images by checking the container end marker.

    Wallhaven/JPEG downloads can be cut short mid-transfer while still having
    a plausible byte count; the decoder then fills the missing scanlines with
    a solid green strip and browsers stall/blank trying to decode them.
    """
    ext = os.path.splitext(name or "")[1].lower()
    if ext in (".jpg", ".jpeg"):
        return len(data) >= 2 and data[-2:] == b"\xff\xd9"
    if ext == ".png":
        return len(data) >= 8 and data[-8:] == b"IEND\xaeB\x60\x82"
    if ext == ".gif":
        return len(data) >= 1 and data[-1:] == b"\x3b"
    # webp/bmp/tiff: rely on byte-count + ffprobe later (no simple trailer).
    return True


def _file_intact(path, ffprobe=None):
    """Check an on-disk image's end marker without decoding the whole file."""
    try:
        with open(path, "rb") as fh:
            fh.seek(0, os.SEEK_END)
            size = fh.tell()
            if size < 16:
                return False
            fh.seek(-16, os.SEEK_END)
            tail = fh.read()
    except OSError:
        return False
    return _image_intact(tail, path)


# 绿条检测缓存：key=(abspath, mtime_ns, size)，文件一变 key 就失效。
# 预览每次切图都会判定当前图，缓存避免同一张图反复跑 ffmpeg 解码。
_GREEN_CACHE = {}   # key="abspath|mtime_ns|size" -> bool，落盘持久化，重启后免解码
_GREEN_SCAN = {"ts": 0.0, "count": 0}   # 全库坏图计数 TTL 缓存（300s）
_GREEN_PERSIST = os.path.join(ETC_DIR, "green_cache.json")
_GREEN_LOADED = False
_GREEN_SAVE_LOCK = threading.Lock()


def _green_cache_load():
    """首次使用时读入绿条判定缓存，避免重启后全库重新解码（约 2 分钟）。"""
    global _GREEN_LOADED
    if _GREEN_LOADED:
        return
    _GREEN_LOADED = True
    try:
        with open(_GREEN_PERSIST, "r", encoding="utf-8") as fh:
            d = json.load(fh)
        if isinstance(d, dict):
            _GREEN_CACHE.update(d)
    except Exception:
        pass


def _green_cache_save(prune=True):
    """落盘绿条判定缓存。prune=False 每片快速写，不逐条 stat；片尾才 prune。"""
    with _GREEN_SAVE_LOCK:
      try:
          live = {}
          for k, v in list(_GREEN_CACHE.items()):
              if not prune:
                  live[k] = v
                  continue
              parts = k.rsplit("|", 2)
              if len(parts) != 3 or not parts[0]:
                  continue
              real = parts[0]
              if real.startswith("@"):
                  real = os.path.join(_green_root(), real[1:])
              try:
                  st = os.stat(real)
              except OSError:
                  continue
              if str(st.st_mtime_ns) == parts[1] and str(st.st_size) == parts[2]:
                  live[k] = v
          tmp = _GREEN_PERSIST + ".tmp"
          with open(tmp, "w", encoding="utf-8") as fh:
              json.dump(live, fh)
          os.replace(tmp, _GREEN_PERSIST)
      except Exception:
          pass


def _file_green_strip(path):
    """检测 JPEG 底部是否有解码填充的纯绿条（截断图的典型症状）。

    某些截断 JPEG 尾部仍带 FF D9（或通过补 EOI 修过），容器校验放行，
    但图像数据缺失的扫描行被解码器填成纯绿 RGB(0,135,0)。对这类图取
    底部两行平均色即可识别。仅对 jpg/jpeg 生效；按 (路径,mtime,size)
    缓存，重复调用零解码开销。
    """
    ext = os.path.splitext(path or "")[1].lower()
    if ext not in (".jpg", ".jpeg"):
        return False
    try:
        st = os.stat(path)
    except OSError:
        return False
    _green_cache_load()
    keys = _green_keys(path, st)
    for _k in keys:
        cached = _GREEN_CACHE.get(_k)
        if cached is not None:
            return cached
    ffmpeg = compress_tools()[0]
    result = False
    if ffmpeg:
        try:
            proc = subprocess.run(
                [ffmpeg, "-v", "error", "-threads", "1", "-i", path,
                 "-vf", "crop=2:2:0:trunc((ih-2)/2)*2,scale=1:1",
                 "-frames:v", "1", "-f", "rawvideo", "-pix_fmt", "rgb24", "-"],
                stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=15)
            px = proc.stdout[:3]
            if len(px) == 3:
                r, g, b = px[0], px[1], px[2]
                result = (r <= 10 and 125 <= g <= 145 and b <= 10)
        except Exception:
            return False          # 超时/异常不写缓存，下次仍会重试，绝不误判为好图
    _GREEN_CACHE[keys[0]] = result
    if len(_GREEN_CACHE) > 20000:  # LRU 淘汰最旧的 2000 条，不再整表清空
        for _k in list(_GREEN_CACHE)[:2000]:
            _GREEN_CACHE.pop(_k, None)
    return result


def _file_broken(path):
    """统一坏图判定：容器尾标记缺失，或底部带解码填充绿条。"""
    return (not _file_intact(path)) or _file_green_strip(path)


# ---- 深度绿条扫描（默认关闭，仅魔术师/体检的批量扫描使用）----
from concurrent.futures import ThreadPoolExecutor

_GREEN_ROOT = None


def _green_root():
    global _GREEN_ROOT
    if _GREEN_ROOT is None:
        try:
            _GREEN_ROOT = os.path.abspath(load_config()["image_root"])
        except Exception:
            _GREEN_ROOT = ""
    return _GREEN_ROOT


def _green_keys(path, st=None):
    """优先写相对路径 key（目录迁移不失效），同时兼容旧绝对路径 key。"""
    try:
        st = st or os.stat(path)
    except OSError:
        return []
    ab = os.path.abspath(path)
    tail = str(st.st_mtime_ns) + "|" + str(st.st_size)
    keys = []
    root = _green_root()
    if root:
        try:
            rel = os.path.relpath(ab, root)
            if rel and not rel.startswith(".."):
                keys.append("@" + rel + "|" + tail)
        except Exception:
            pass
    keys.append(ab + "|" + tail)
    return keys


def _green_cache_has(path):
    """已有绿条判定结果（非 JPG 无需 ffmpeg，视为已处理）。"""
    if os.path.splitext(path or "")[1].lower() not in (".jpg", ".jpeg"):
        return True
    _green_cache_load()
    try:
        st = os.stat(path)
    except OSError:
        return True
    return any(k in _GREEN_CACHE for k in _green_keys(path, st))


_DEEP_META_PATH = os.path.join(ETC_DIR, "deep_scan_meta.json")
_DEEP_META = None
_DEEP_STATE = {"running": False, "done": 0, "total": 0, "broken": 0, "est": 0.0,
               "started": 0.0, "error": "", "result": None, "cancelled": False}
_DEEP_GATE = threading.Lock()
_DEEP_WARM_Q = queue.Queue()


def _deep_meta():
    global _DEEP_META
    if _DEEP_META is None:
        try:
            with open(_DEEP_META_PATH, "r", encoding="utf-8") as fh:
                d = json.load(fh)
            _DEEP_META = d if isinstance(d, dict) else {}
        except Exception:
            _DEEP_META = {}
    return _DEEP_META


def _deep_meta_save():
    try:
        tmp = _DEEP_META_PATH + ".tmp"
        with open(tmp, "w", encoding="utf-8") as fh:
            json.dump(_DEEP_META, fh)
        os.replace(tmp, _DEEP_META_PATH)
    except Exception:
        pass


def _deep_workers():
    """低配机不能写死 8 线程：最多 4 个，且不超过一半核数。"""
    return max(1, min(4, (os.cpu_count() or 2) // 2))


def _deep_enabled():
    try:
        return bool(load_config().get("deep_scan"))
    except Exception:
        return False


def _safe_size(p):
    try:
        return os.path.getsize(p)
    except OSError:
        return 0


def _deep_candidates():
    """去重后的现存采集图 [(绝对路径, 分类 tag)]，tag=None 表示备份目录。"""
    out, seen = [], set()
    for path, tag in all_image_paths():
        real = os.path.abspath(path)
        if real in seen:
            continue
        seen.add(real)
        if image_wid(real) and os.path.isfile(real):
            out.append((real, tag))
    return out


def _deep_estimate(cands):
    """按文件大小分层等距采样 24 张标定耗时，估算全库秒数；结果缓存 7 天。"""
    n = len(cands)
    if not n:
        return 0.0
    cores = os.cpu_count() or 2
    key = "%d|%d" % (n, cores)
    meta = _deep_meta()
    rec = meta.get(key)
    if isinstance(rec, dict) and time.time() - float(rec.get("ts", 0)) < 7 * 86400:
        return float(rec.get("sec", 0.0))
    k = min(24, n)
    ordered = sorted(cands, key=_safe_size)
    step = max(1, n // k)
    sample = ordered[::step][:k]
    t0 = time.time()
    try:
        with ThreadPoolExecutor(max_workers=_deep_workers()) as ex:
            list(ex.map(_file_broken, sample))
    except Exception:
        pass
    est = max(0.05, time.time() - t0) * n / max(1, len(sample)) * 1.15
    meta[key] = {"sec": round(est, 2), "ts": time.time(), "n": n, "cores": cores}
    if len(meta) > 12:
        for _k in list(meta)[:len(meta) - 12]:
            meta.pop(_k, None)
    _deep_meta_save()
    return est


def _deep_scan(cands, state=None):
    """分片扫描：每片 50 张并逐片落盘缓存，随时可中断/重启续跑。返回坏图路径。"""
    from concurrent.futures import ThreadPoolExecutor
    st = state if state is not None else _DEEP_STATE
    st["running"] = True
    st["cancelled"] = False
    st["error"] = ""
    st["total"] = len(cands)
    st["done"] = 0
    st["broken"] = 0
    st["started"] = time.time()
    bad, need = [], []
    for p in cands:
        if st["cancelled"]:
            break
        if not _file_intact(p):
            bad.append(p)
        elif not _green_cache_has(p):
            need.append(p)
    st["done"] = len(cands) - len(need)
    st["broken"] = len(bad)
    _green_cache_save(prune=False)
    i = 0
    while i < len(need) and not st["cancelled"]:
        chunk = need[i:i + 50]
        i += len(chunk)
        try:
            with ThreadPoolExecutor(max_workers=_deep_workers()) as ex:
                flags = list(ex.map(_file_broken, chunk))
        except Exception as exc:
            st["error"] = str(exc)[:200]
            break
        for p, flag in zip(chunk, flags):
            if flag:
                bad.append(p)
        st["done"] = min(st["total"], st["done"] + len(chunk))
        st["broken"] = len(bad)
        _green_cache_save(prune=False)   # 每片落盘：中断不丢已完成结果
    st["running"] = False
    st["done"] = st["total"]
    _green_cache_save(prune=True)
    return bad


def _deep_purge_async(category=None):
    """后台执行魔术师第三步；同一时刻只允许一个深度任务。返回是否成功启动。"""
    if not _DEEP_GATE.acquire(False):
        return False
    _DEEP_STATE["running"] = True
    _DEEP_STATE["result"] = None
    _DEEP_STATE["started"] = time.time()

    def job():
        try:
            cands = _deep_candidates()
            tagmap = dict(cands)
            _DEEP_STATE["est"] = _deep_estimate([p for p, _t in cands])
            bad = _deep_scan([p for p, _t in cands], _DEEP_STATE)
            in_cat = sum(1 for p in bad if tagmap.get(p) is not None)
            in_backup = sum(1 for p in bad if tagmap.get(p) is None)
            removed = failed = 0
            by_folder = {}
            for real in bad:
                try:
                    os.unlink(real)
                except OSError:
                    failed += 1
                    continue
                removed += 1
                by_folder.setdefault(os.path.dirname(real), set()).add(image_wid(real))
            records = 0
            for folder, wids in by_folder.items():
                records += remove_downloaded_records_in(folder, wids)
            if removed:
                _cache["ts"] = 0.0
                _GREEN_SCAN["ts"] = 0.0
            _DEEP_STATE["result"] = {
                "ok": True, "bad_scanned": len(cands), "bad_removed": removed,
                "bad_records": records, "bad_failed": failed,
                "bad_in_category": in_cat, "bad_in_backup": in_backup}
            log("deep purge done: %d/%d removed, %d records" % (removed, len(cands), records))
        except Exception as exc:
            _DEEP_STATE["error"] = str(exc)[:300]
            _DEEP_STATE["result"] = {"ok": False, "error": str(exc)[:300]}
        finally:
            _DEEP_STATE["running"] = False
            _green_cache_save()
            _DEEP_GATE.release()

    threading.Thread(target=job, daemon=True, name="deep-purge").start()
    return True


def _warm_green_cache(path):
    """写入侧预热：采集/压缩落盘后排队判定，不阻塞任务线程。"""
    if not _deep_enabled():
        return
    try:
        _DEEP_WARM_Q.put_nowait(path)
    except Exception:
        pass


def _deep_warm_loop():
    n = 0
    while True:
        path = _DEEP_WARM_Q.get()
        try:
            if os.path.isfile(path):
                _file_green_strip(path)
                n += 1
                if n % 20 == 0:
                    _green_cache_save(prune=False)
        except Exception:
            pass
        finally:
            _DEEP_WARM_Q.task_done()


threading.Thread(target=_deep_warm_loop, daemon=True, name="green-warm").start()


def _size_kb(path):
    try:
        return (os.path.getsize(path) + 1023) // 1024
    except OSError:
        return 0


def compress_images(cfg, ctx=None):
    """Compress one directory in place using the system ffmpeg / ffprobe.

    Steps per image: backup original -> decode original once, scale tall
    images by height -> encode to JPG at a quality mapped from the 1-100
    setting -> step down quality (re-encoding from the ORIGINAL each time,
    never from a previous lossy pass) until the size ceiling is met ->
    atomic replace -> drop the original non-JPG file. Files already within
    every limit are left untouched. Fully cancellable via ctx.
    """
    ctx = ctx or _LegacyFetchCtx()
    setst, note = ctx.set, ctx.note
    ffmpeg, ffprobe = compress_tools()
    if not ffmpeg or not ffprobe:
        _fetch_fail("未找到 ffmpeg（ffmpeg / ffprobe），无法压缩", ctx)
        return

    src = cfg["src_dir"]
    backup = cfg["backup_dir"]
    if not os.path.isdir(src):
        _fetch_fail("源目录不存在或无权限：%s" % src, ctx)
        return
    if not os.access(src, os.R_OK | os.W_OK):
        _fetch_fail("源目录不可读写：%s。请到 设置 → 应用管理 → RanPix → 权限设置 授权该目录" % src, ctx)
        return
    if backup:
        try:
            os.makedirs(backup, exist_ok=True)
        except OSError as exc:
            _fetch_fail("无法创建备份目录 %s：%s" % (backup, exc), ctx)
            return
        if not os.access(backup, os.W_OK):
            _fetch_fail("备份目录不可写：%s。请先在应用权限设置里授权" % backup, ctx)
            return

    max_h = cfg["max_height"]
    max_kb = cfg["max_size_mb"] * 1024 if cfg["max_size_mb"] else 0
    qs_best = _imq_to_qscale(cfg["q_max"])    # higher quality -> smaller qscale
    qs_worst = _imq_to_qscale(cfg["q_min"])   # quality floor -> larger qscale
    if qs_best > qs_worst:
        qs_best, qs_worst = qs_worst, qs_best
    to_jpg = bool(cfg["to_jpg"])
    tmpdir = os.path.join(src, ".image_compress_tmp")
    try:
        os.makedirs(tmpdir, exist_ok=True)
    except OSError as exc:
        _fetch_fail("无法创建临时目录：%s" % exc, ctx)
        return

    # 主文件名（不含扩展名）集合：备份目录里已有的同名图片不再重复备份。
    # 文件名相同但格式不同（a.jpg / a.png）视为同名。
    backed_stems = set()
    # 本次真正落到备份目录的采集图 ID，任务收尾时登记进备份目录自己的
    # imageid.list.txt（该文件 = 所在文件夹的图片索引）。
    backed_wids = set()
    if backup:
        try:
            with os.scandir(backup) as bit:
                for be in bit:
                    if be.is_file():
                        backed_stems.add(os.path.splitext(be.name)[0])
        except OSError:
            pass

    # 去重备份：备份前扫描全库已有采集图 ID，同 ID 原图不再备份。
    # 源目录自身排除，避免源图自我命中；只在真正备份时才登记下载记录。
    dedup_wids = set()
    if cfg.get("dedup_backup") and not backup:
        note("未设置备份目录，跳过去重备份")
    if cfg.get("dedup_backup") and backup:
        _cache["ts"] = 0   # 强制刷新分类缓存，扫到当前全库状态
        dedup_wids = gallery_wids(src)
        note("去重备份：全库已有 %d 个采集图 ID，同 ID 原图将跳过备份" % len(dedup_wids))

    def _backup_original(path, name):
        """备份原图；备份目录已有同名（忽略格式）则跳过。返回是否可用。

        采集图（wallhaven-<id>）落盘后同步把 ID 记入 backed_wids，收尾时
        写进备份目录的 imageid.list.txt，让「每个文件夹的索引=现存图片」成立。
        自传图取不到 wid，不写索引。
        """
        if not backup:
            return True
        stem = os.path.splitext(name)[0]
        wid = image_wid(name)
        if wid and wid in dedup_wids:
            # 全库已有同 ID 图片：跳过备份，且不登记下载记录（备份目录无此文件）
            return True
        if stem in backed_stems:
            if wid:
                backed_wids.add(wid)
            return True
        bpath = os.path.join(backup, name)
        if os.path.exists(bpath):
            backed_stems.add(stem)
            if wid:
                backed_wids.add(wid)
            return True
        try:
            shutil.copy2(path, bpath)
            backed_stems.add(stem)
            if wid:
                backed_wids.add(wid)
            return True
        except OSError as exc:
            note("备份失败，跳过：%s（%s）" % (name, exc))
            return False

    # Gather candidate files (this directory, optionally recursive).
    files = []
    try:
        if cfg["recursive"]:
            for root, _dirs, names in os.walk(src):
                if os.path.abspath(root).startswith(os.path.abspath(tmpdir)):
                    continue
                for n in names:
                    p = os.path.join(root, n)
                    if os.path.splitext(n)[1].lower() in COMPRESS_FORMATS:
                        files.append(p)
        else:
            with os.scandir(src) as it:
                for e in it:
                    if e.is_file() and os.path.splitext(e.name)[1].lower() in COMPRESS_FORMATS:
                        files.append(e.path)
    except OSError as exc:
        _fetch_fail("扫描目录失败：%s" % exc, ctx)
        return
    files.sort()

    # 全量备份 / 去重备份：备份源目录所有图片（含非压缩候选的 webp/gif），跳过同名。
    # 去重备份时 _backup_original 内部按 dedup_wids 跳过全库已有同 ID 的图，
    # 这样不需要压缩的图（短边/体积达标）也会被备份。
    backed = 0
    any_backup = cfg.get("full_backup") or cfg.get("dedup_backup")
    if any_backup and not backup:
        note("未设置备份目录，跳过备份")
    if any_backup and backup:
        allimgs = []
        try:
            if cfg["recursive"]:
                for root, _dirs, names in os.walk(src):
                    if os.path.abspath(root).startswith(os.path.abspath(tmpdir)):
                        continue
                    for n in names:
                        if os.path.splitext(n)[1].lower() in SUPPORTED:
                            allimgs.append(os.path.join(root, n))
            else:
                with os.scandir(src) as it:
                    for e in it:
                        if e.is_file() and os.path.splitext(e.name)[1].lower() in SUPPORTED:
                            allimgs.append(e.path)
        except OSError as exc:
            _fetch_fail("备份扫描失败：%s" % exc, ctx)
            return
        allimgs.sort()
        for p in allimgs:
            if ctx.cancelled():
                break
            if not _file_intact(p, ffprobe):
                note("备份跳过损坏图片：%s" % os.path.basename(p))
                continue
            before = len(backed_stems)
            if _backup_original(p, os.path.basename(p)) and len(backed_stems) > before:
                backed += 1
        if cfg.get("dedup_backup"):
            note("去重备份：已备份 %d 张（共 %d 张，同 ID 已存在/同名/失败跳过 %d 张）"
                 % (backed, len(allimgs), len(allimgs) - backed))
        else:
            note("全量备份：已备份 %d 张（共 %d 张，同名或失败跳过 %d 张）"
                 % (backed, len(allimgs), len(allimgs) - backed))

    setst(target=src, done=0, total=len(files), page=0, error="")
    if not backup:
        note("未设置备份目录：本次不备份原图")
    note("开始压缩：%s（共 %d 张候选，短边≤%s，体积≤%s，编码 ffmpeg）"
         % (src, len(files), max_h or "不限", (str(cfg["max_size_mb"]) + "MB") if max_kb else "不限"))

    done = 0
    skipped = 0
    failed = 0
    saved_kb = 0
    try:
        for idx, path in enumerate(files):
            if ctx.cancelled():
                break
            name = os.path.basename(path)
            ext = os.path.splitext(name)[1].lower()
            is_jpg = ext in (".jpg", ".jpeg")
            if not is_jpg and not to_jpg:
                skipped += 1
                continue

            if not _file_intact(path, ffprobe):
                note("跳过损坏图片（数据被截断/缺结束标记）：%s" % name)
                skipped += 1
                continue
            width, height = _img_dims(ffprobe, path, ctx)
            size_kb = _size_kb(path)
            if not height or not width or not size_kb:
                note("跳过无效图片：%s" % name)
                skipped += 1
                continue
            short_edge = min(width, height)
            need = (max_h and short_edge > max_h) or (max_kb and size_kb > max_kb) or (not is_jpg)
            if not need:
                skipped += 1
                continue

            note("处理 %d/%d：%s（%dx%d，%dKB，%s）" %
                 (idx + 1, len(files), name, width, height, size_kb, ext.lstrip(".").upper()))
            base = os.path.splitext(name)[0]
            final = os.path.join(os.path.dirname(path), base + ".jpg")
            if os.path.abspath(final) == os.path.abspath(path):
                final = path
            work = os.path.join(tmpdir, base + ".work.jpg")
            try:
                if os.path.exists(work):
                    os.unlink(work)
            except OSError:
                pass

            # 1) backup original (once, keeps original format & full detail;
            #    skip if a same-name image already exists in backup dir)
            # 去重/全量备份已在循环前统一备份所有图，这里不再重复。
            if not any_backup:
                if not _backup_original(path, name):
                    failed += 1
                    continue

            # Scale by SHORT EDGE (the smaller of width/height) when it exceeds
            # the ceiling. Pin that short edge to the ceiling and let ffmpeg
            # derive the other side ("-2" keeps aspect ratio and rounds to an
            # even number, required by JPEG yuv420p).
            vf = None
            if max_h and short_edge > max_h:
                edge = (max_h // 2) * 2 or 2
                if height <= width:          # landscape: height is the short edge
                    vf = "scale=-2:%d" % edge
                else:                        # portrait: width is the short edge
                    vf = "scale=%d:-2" % edge

            def encode(qscale):
                # Always decode from the ORIGINAL file so repeated passes never
                # stack lossy re-encoding artifacts on top of each other.
                argv = _ffmpeg_decode_argv(ffmpeg, path)
                if vf:
                    argv += ["-vf", vf]
                argv += ["-q:v", str(qscale), work]
                return _run_tool(argv, timeout=180, ctx=ctx)

            # 2) first encode at the best mapped quality
            ok, err = encode(qs_best)
            if not ok or not _size_kb(work):
                note("编码 JPG 失败，跳过：%s（%s）" % (name, (err or "")[:60]))
                failed += 1
                continue

            # 3) step down quality while the file is still over the size cap
            if max_kb:
                q = qs_best
                while _size_kb(work) > max_kb and q < qs_worst:
                    if ctx.cancelled():
                        raise _FetchCancelled()
                    q += 1
                    ok2, err2 = encode(q)
                    if not ok2 or not _size_kb(work):
                        break

            new_kb = _size_kb(work)
            if not new_kb:
                note("压缩结果无效，跳过：%s" % name)
                failed += 1
                continue
            try:
                os.replace(work, final)
                _warm_green_cache(final)
            except OSError as exc:
                note("替换失败，跳过：%s（%s）" % (name, exc))
                failed += 1
                continue
            # 4) drop the original non-JPG file after a successful replace
            if not is_jpg and os.path.abspath(final) != os.path.abspath(path):
                try:
                    os.unlink(path)
                except OSError:
                    pass
            if new_kb < size_kb:
                saved_kb += size_kb - new_kb
            done += 1
            setst(done=done)
            nw, nh = _img_dims(ffprobe, final, ctx)
            note("完成：%s → %dx%d，%dKB（原 %dKB）" %
                 (os.path.basename(final), nw, nh, new_kb, size_kb))
    finally:
        # 备份目录的 imageid.list.txt = 该文件夹的图片索引：把本次落盘的采集图
        # ID 登记进去（含取消时已备份的部分），保证「有图必有记录」。
        if backup and backed_wids:
            n = add_downloaded_records(backup, backed_wids)
            if n:
                note("备份索引：新增 %d 条下载记录（备份目录 %s）"
                     % (n, os.path.basename(backup)))
        try:
            shutil.rmtree(tmpdir, ignore_errors=True)
        except OSError:
            pass
        cancelled = ctx.cancelled()
        setst(running=False, finished=time.time(),
              phase="cancelled" if cancelled else "done",
              error="" if (done or cancelled or skipped) else "没有需要处理的文件")
        note("压缩结束：处理 %d 张，跳过 %d 张，失败 %d 张，共省 %.1f MB%s"
             % (done, skipped, failed, saved_kb / 1024.0, "（已取消）" if cancelled else ""))


# ---------------------------------------------------------------------------
# Scheduled collection tasks (task mode). All task definitions live in one
# JSON file; a single worker executes queued jobs serially so wallhaven is
# never hammered by overlapping requests. Zero third-party dependencies.
# ---------------------------------------------------------------------------
TASKS_PATH = os.path.join(ETC_DIR, "tasks.json")
_tasks_lock = threading.RLock()
_tasks = []                       # list of persisted task dicts
_task_rt = {}                     # task id -> runtime dict
_task_queue = queue.Queue()
_sched_stop = threading.Event()
_queued_today = set()              # (task id, YYYY-MM-DD) claimed by scheduler


def valid_time(value):
    m = re.match(r"^\s*(\d{1,2}):(\d{2})\s*$", str(value or ""))
    if not m:
        return ""
    h, mi = int(m.group(1)), int(m.group(2))
    if not (0 <= h <= 23 and 0 <= mi <= 59):
        return ""
    return "%02d:%02d" % (h, mi)


def new_task_id():
    return "t%d%03d" % (int(time.time()), random.randint(0, 999))


def task_rt(tid):
    with _tasks_lock:
        rt = _task_rt.get(tid)
        if rt is None:
            rt = {"running": False, "phase": "idle", "done": 0, "total": 0,
                  "page": 0, "log": [], "finished": 0, "started": 0,
                  "error": "", "target": "", "cancel": threading.Event()}
            _task_rt[tid] = rt
        return rt


def any_task_running():
    """是否有采集/压缩任务正在运行。

    魔术师补拉黑会强制重扫并把「imageid.list.txt 有记录但当前无文件」的 ID
    拉黑；采集任务若处于「已清空目标目录、新图尚未下完」的窗口，整批 ID 会
    被误判成外部删除。故魔术师执行前先避开任务运行期。
    """
    with _tasks_lock:
        return any(bool(rt.get("running")) for rt in _task_rt.values())


def valid_days(value):
    """Weekday set: 1=Mon ... 7=Sun. Empty string means one-shot."""
    raw = str(value or "")
    return "".join(d for d in "1234567" if d in raw)


def load_tasks():
    global _tasks
    loaded = []
    try:
        with open(TASKS_PATH, "r", encoding="utf-8") as fh:
            data = json.load(fh)
        items = data.get("tasks") if isinstance(data, dict) else data
        if isinstance(items, list):
            for it in items:
                if not isinstance(it, dict):
                    continue
                kind = str(it.get("type") or "fetch").strip()
                if kind not in ("fetch", "compress"):
                    kind = "fetch"           # legacy tasks have no type field
                if kind == "compress":
                    cfg, err = compress_valid(it.get("cfg") or {})
                else:
                    cfg, err = fetch_valid(it.get("cfg") or {})
                    if not err:
                        cfg = apply_global_key(cfg)
                if err:
                    continue
                tid = str(it.get("id") or "").strip() or new_task_id()
                try:
                    cnt = int(it.get("last_count") or 0)
                except (TypeError, ValueError):
                    cnt = 0
                # Migrate v1.3 tasks: loop=True -> every day, loop=False -> once.
                days = it.get("days")
                if days is None:
                    days = "1234567" if it.get("loop", True) else ""
                loaded.append({
                    "id": tid,
                    "type": kind,
                    "name": str(it.get("name") or "未命名任务").strip()[:60] or "未命名任务",
                    "enabled": bool(it.get("enabled", True)),
                    "time": valid_time(it.get("time")) or "03:00",
                    "days": valid_days(days),
                    "last_run": str(it.get("last_run") or ""),
                    "last_scheduled_run": str(it.get("last_scheduled_run") or ""),
                    "last_status": str(it.get("last_status") or "idle"),
                    "last_count": cnt,
                    "cfg": cfg,
                })
    except (OSError, ValueError):
        pass
    with _tasks_lock:
        _tasks = loaded
        for t in _tasks:
            task_rt(t["id"])


def save_tasks():
    with _tasks_lock:
        payload = {"tasks": [dict(t) for t in _tasks]}
    tmp = TASKS_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as fh:
        json.dump(payload, fh, ensure_ascii=False, indent=2)
    os.replace(tmp, TASKS_PATH)
    try:
        os.chmod(TASKS_PATH, 0o600)   # may contain an API key
    except OSError:
        pass


def task_public(t, rt=None):
    rt = rt or task_rt(t["id"])
    cfg = t["cfg"]
    kind = t.get("type", "fetch")
    if kind == "compress":
        pub_cfg = {k: cfg.get(k, v) for k, v in COMPRESS_DEFAULTS.items()}
        target, count = cfg["src_dir"], 0
    else:
        # Full filter config for the edit form; never echo back the API key.
        pub_cfg = {k: cfg.get(k, v) for k, v in FETCH_DEFAULTS.items() if k != "api_key"}
        target, count = cfg["target"], cfg["count"]
    return {
        "id": t["id"], "type": kind, "name": t["name"], "enabled": t["enabled"],
        "time": t["time"], "days": t.get("days", ""),
        "loop": bool(t.get("days", "")),   # kept for older clients
        "last_run": t["last_run"], "last_scheduled_run": t.get("last_scheduled_run", ""),
        "last_status": t["last_status"],
        "last_count": t["last_count"],
        "cfg": pub_cfg,
        "target": target, "count": count,
        "running": rt["running"], "phase": rt["phase"],
        "done": rt["done"], "total": rt["total"], "page": rt["page"],
        "error": rt["error"], "finished": rt["finished"],
        "log": list(rt["log"]),
    }


class _TaskFetchCtx:
    """wh_collect context bound to one task's runtime state."""
    def __init__(self, tid):
        self.tid = tid
        self.rt = task_rt(tid)

    def set(self, **kw):
        with _tasks_lock:
            self.rt.update(kw)

    def note(self, text):
        with _tasks_lock:
            lines = self.rt["log"]
            lines.append(text)
            if len(lines) > 80:
                del lines[:len(lines) - 80]
        log("task[%s] %s" % (self.tid, text))

    def cancelled(self):
        return self.rt["cancel"].is_set()

    def wait(self, sec):
        return self.rt["cancel"].wait(sec)


def run_task_job(tid, scheduled=False):
    """Execute one task in the single worker thread.

    scheduled=True 表示由定时调度器入队，完成时写 last_scheduled_run；
    手动点「立即运行」不写，避免占用当天的定时额度。
    """
    with _tasks_lock:
        t = next((x for x in _tasks if x["id"] == tid), None)
    if not t:
        return
    rt = task_rt(tid)
    kind = t.get("type", "fetch")
    cfg = t["cfg"]
    if kind == "compress":
        target0, total0 = cfg["src_dir"], 0   # totals filled after directory scan
    else:
        target0, total0 = cfg["target"], cfg["count"]
    with _tasks_lock:
        rt["cancel"].clear()
        rt.update(running=True, phase="running", done=0,
                  total=total0, page=0, error="",
                  started=time.time(), finished=0, target=target0, log=[])
    ctx = _TaskFetchCtx(tid)
    ctx.note("开始执行任务：%s（%s，%s）" % (t["name"], t["time"], "定时" if scheduled else "手动"))
    try:
        if kind == "compress":
            compress_images(dict(cfg), ctx)
            _cache["ts"] = 0.0            # compressed files changed -> refresh APIs
        else:
            # 采集前补拉黑：把「imageid.list.txt 有记录但文件已不在」的 ID 写入全局黑名单，
            # 防止换分类采集时把外部删掉的图重新下载回来。任务在单线程 worker 串行执行，
            # 且此处早于 wh_collect 的清空目录逻辑，不会把正在下载的图误判为已删除。
            try:
                sok, sw = sweep_missing_blacklist()
                if sok and sw.get("added"):
                    ctx.note("采集前补拉黑：新拉黑 %d 个 ID（黑名单共 %d），清理失效记录 %d 条"
                             % (sw["added"], sw["total"], sw.get("records_removed", 0)))
                elif not sok:
                    ctx.note("采集前补拉黑失败：%s" % sw)
            except Exception as exc:
                log("pre-fetch blacklist sweep failed: %s" % exc)
            run_cfg = apply_global_key(dict(cfg))
            if not run_cfg["api_key"] and run_cfg["purity"] != "100":
                ctx.note("未填写 API Key，按规则强制仅下载 SFW")
            wh_collect(run_cfg, ctx)
    except _FetchCancelled:
        # wh_collect's finally already finalised the stop; keep the cancelled
        # phase instead of letting the generic handler below turn it into error.
        pass
    except Exception as exc:
        log("task[%s] unexpected error: %s" % (tid, exc))
        _fetch_fail("任务异常：%s" % exc, ctx)
    finally:
        phase = rt["phase"]
        if phase == "cancelled":
            status = "cancelled"
        elif phase == "error":
            status = "error"
        elif rt["done"]:
            status = "done"
        else:
            status = "empty"
        with _tasks_lock:
            t["last_run"] = time.strftime("%Y-%m-%d %H:%M")
            if scheduled:
                t["last_scheduled_run"] = t["last_run"]
            t["last_status"] = status
            t["last_count"] = rt["done"]
            if not t.get("days"):
                t["enabled"] = False          # one-shot: auto-disable after first run
            rt["running"] = False
        _cache["ts"] = 0.0
        save_tasks()


def _task_worker():
    while True:
        item = _task_queue.get()
        try:
            if isinstance(item, tuple):
                tid, scheduled = item[0], bool(item[1])
            else:
                tid, scheduled = item, False
            run_task_job(tid, scheduled)
        except Exception as exc:
            log("task worker error: %s" % exc)
        finally:
            _task_queue.task_done()


def _scheduler_loop():
    log("task scheduler started (weekday fixed-time, 20s tick)")
    while not _sched_stop.wait(20):
        try:
            now = time.localtime()
            hhmm = "%02d:%02d" % (now.tm_hour, now.tm_min)
            today = time.strftime("%Y-%m-%d")
            wd = str(now.tm_wday + 1)           # time.localtime: 0=Mon .. 6=Sun
            with _tasks_lock:
                due = []
                for t in _tasks:
                    if not t["enabled"]:
                        continue
                    if t.get("last_scheduled_run", "").startswith(today):
                        continue
                    if hhmm != t["time"]:        # only fire during the scheduled minute
                        continue
                    days = t.get("days", "")
                    if days and wd not in days:  # empty days = one-shot, any day
                        continue
                    key = (t["id"], today)
                    if key in _queued_today:
                        continue
                    _queued_today.add(key)
                    due.append(t["id"])
            for tid in due:
                _task_queue.put((tid, True))
                log("scheduler: queued task %s" % tid)
        except Exception as exc:
            log("scheduler error: %s" % exc)


def start_tasks():
    load_tasks()
    threading.Thread(target=_task_worker, daemon=True).start()
    threading.Thread(target=_scheduler_loop, daemon=True).start()



PAGE = Template("""<!doctype html><html lang="zh-CN" data-theme="$theme"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1,maximum-scale=1,user-scalable=no,viewport-fit=cover">
<link rel="icon" type="image/png" href="$base/_favicon">
<title>$title · 燃图</title>
<script>(function(){var h=document.documentElement,p=h.getAttribute('data-theme')||'auto',
m=window.matchMedia&&window.matchMedia('(prefers-color-scheme: dark)');
/* 主题按设备独立：本机选择存 localStorage，不写服务端配置，手机/电脑互不同步 */
try{var s=localStorage.getItem('ranpix_theme');if(s==='auto'||s==='light'||s==='dark')p=s;}catch(e){}
h.setAttribute('data-theme',p);
function ap(){var d=p==='dark'||(p==='auto'&&m&&m.matches);if(d)h.classList.add('theme-dark');else h.classList.remove('theme-dark');}
ap();window.rpTheme=function(v){p=v;h.setAttribute('data-theme',v);try{localStorage.setItem('ranpix_theme',v)}catch(e){};ap();};
if(m){var f=function(){if((h.getAttribute('data-theme')||'auto')==='auto')ap();};
if(m.addEventListener)m.addEventListener('change',f);else if(m.addListener)m.addListener(f);}})();</script>
<style>
:root{color-scheme:light;
--brand:#4a63d8;--ink:#1f2328;--muted:#656d76;--line:#e3e6ea;
--c-run:#2f7de1;--c-set:#0f9b8e;--c-api:#7a5af0;--c-wall:#e0703a;--c-zip:#2f9e66;--c-help:#8a94a3}
*{box-sizing:border-box;-webkit-user-select:none;user-select:none;-webkit-touch-callout:none}
html,body{max-width:100%;height:100%;overflow:hidden;overscroll-behavior-x:none}
body{margin:0;background:#f5f7fa;
color:var(--ink);-webkit-text-size-adjust:100%;touch-action:pan-y;
font:14px/1.6 "PingFang SC","SF Pro Text","Helvetica Neue","Helvetica",Arial,sans-serif}
.wrap{max-width:920px;margin:26px auto 56px;padding:0 20px}
/* two-column shell: left nav + right content */
.layout{display:flex;gap:18px;max-width:1180px;height:100vh;height:100dvh;
margin:0 auto;padding:18px 20px;align-items:flex-start}
/* 左侧列：标签栏卡片 + 下方独立魔术师模块（两者互不嵌套） */
.leftcol{width:196px;flex:0 0 196px;height:100%;display:flex;flex-direction:column;gap:12px;align-self:stretch}
.leftcol>.side{width:100%;flex:0 1 auto;max-height:none;overflow-y:auto}
.side{width:196px;flex:0 0 196px;background:#fff;border:1px solid var(--line);border-radius:14px;
 box-shadow:0 2px 10px rgba(31,35,40,.05);padding:14px 10px;
 height:auto;max-height:100%;overflow-y:auto;align-self:flex-start}
.brand{display:flex;align-items:center;gap:10px;padding:2px 8px 14px;margin-bottom:10px;border-bottom:1px solid var(--line)}
.brand img{width:34px;height:34px;border-radius:9px;flex:none}
.brand b{font-size:16px;font-weight:650;color:#1f2328;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.nav{display:flex;flex-direction:column;gap:3px}
.nav a{display:flex;align-items:center;gap:10px;padding:10px 12px;border-radius:9px;
 color:#5b6472;font-size:14px;cursor:pointer;user-select:none;white-space:nowrap}
.nav a:hover{background:#f3f6fb;color:#2b3340}
.nav a.on{background:#eaf0ff;color:var(--brand);font-weight:600}
.nav a svg{width:17px;height:17px;flex:none;stroke:currentColor;fill:none;stroke-width:1.8;
 stroke-linecap:round;stroke-linejoin:round}
.nav a svg.ico-f{display:none;fill:currentColor;stroke:none}
/* 标签栏选中项：图标切换为面型（电脑端+手机端通用），未选中保持线型 */
.nav a.on svg:not(.ico-f){display:none}
.nav a.on svg.ico-f{display:block}
/* 右侧内容区整体不滚动；卡片自己撑满高度，滚动交给卡片内部的 .card-body */
.main{flex:1;min-width:0;height:100%;overflow:hidden;padding:0}
.panel{display:none}
.panel.on{display:flex;flex-direction:column;height:100%;min-height:0}
.head{display:flex;flex-wrap:wrap;align-items:center;gap:8px 12px;min-width:0;
background:linear-gradient(120deg,#4a63d8,#6a7ce8);border-radius:14px;padding:14px 18px;
box-shadow:0 6px 18px rgba(74,99,216,.24)}
.head img{width:44px;height:44px;border-radius:11px;flex:none}
h1{font-size:20px;font-weight:650;color:#fff;margin:0;min-width:0;overflow-wrap:anywhere}
.head .badge{background:rgba(255,255,255,.22);color:#fff;font-weight:500}
/* 卡片本体固定：撑满面板高度，自身不滚动；标题栏钉在顶部，只有 .card-body 内部滚动 */
.card{position:relative;background:#fff;border:1px solid var(--line);border-radius:12px;min-width:0;
 box-shadow:0 2px 10px rgba(31,35,40,.05)}
/* 卡片高度随内容自适应（短内容收缩、长内容封顶 max-height:100% 后由内部 .card-body 滚动）；
   图片预览弹层的 .card 走自己的 #pv .card 规则，不受影响 */
.main .card{display:flex;flex-direction:column;flex:0 1 auto;height:auto;max-height:100%;min-height:0;margin:0;overflow:hidden}
/* padding-top 26px 使标题分割线与左侧品牌图标下的分割线精确对齐 */
.card h2{flex:0 0 auto;font-size:15px;font-weight:600;margin:0;display:flex;align-items:center;gap:9px;
 position:relative;background:#fff;padding:26px 20px 14px 22px;border-bottom:1px solid var(--line)}
/* 卡片内容滚动区：滚动条紧贴卡片内侧右缘，滚动只发生在这里，不带动标题和卡片 */
.card-body{flex:0 1 auto;min-height:0;overflow-y:auto;overflow-x:hidden;overscroll-behavior:contain;
 padding:16px 20px 20px 22px;scrollbar-gutter:stable}
.card h2::before{content:"";width:7px;height:15px;border-radius:3px;background:var(--accent,#c9d0da);flex:none}
.c-run{--accent:var(--c-run)}.c-set{--accent:var(--c-set)}.c-api{--accent:var(--c-api)}
.theme-icon{position:absolute;right:20px;top:calc(50% + 6px);transform:translateY(-50%);display:inline-flex;align-items:center;justify-content:center;
 width:30px;height:30px;padding:0;border:0;background:transparent;color:inherit;border-radius:6px;
 cursor:pointer;-webkit-tap-highlight-color:transparent;outline:none}
.theme-icon:hover,.theme-icon:active,.theme-icon:focus{background:transparent}
.theme-icon svg{width:18px;height:18px;stroke:currentColor;fill:none;stroke-width:1.7;
 stroke-linecap:round;stroke-linejoin:round}
.c-wall{--accent:var(--c-wall)}.c-zip{--accent:var(--c-zip)}.c-help{--accent:var(--c-help)}
/* 使用说明常驻展开（无折叠）；标题固定在卡片顶部，内容在 help-body 内滚动 */
.help-summary{font-size:15px;font-weight:600;
display:flex;align-items:center;gap:8px;min-height:24px;
background:#fff;padding:26px 20px 14px 22px;margin:0;border-bottom:1px solid var(--line)}
.help-summary::after{content:"";width:7px;height:15px;border-radius:3px;background:var(--accent,#c9d0da);order:-1}
/* helpbox 撑满卡片；标题固定，正文 help-body 作为直接 flex 子项才能收缩滚动 */
#helpbox{display:flex;flex-direction:column;flex:0 1 auto;height:auto;max-height:100%;min-height:0}
.help-body{flex:0 1 auto;min-height:0;overflow-y:auto;overflow-x:hidden;overscroll-behavior:contain;
 padding:16px 20px 20px 22px;scrollbar-gutter:stable}
/* 手机端专用折叠「使用说明」：桌面端隐藏，仍走独立导航标签 */
.m-help{display:none}
code{background:#f1f3f5;padding:2px 6px;border-radius:5px;font-size:12.5px;
word-break:break-all;overflow-wrap:anywhere}
a{color:#185fa5;text-decoration:none;overflow-wrap:anywhere}
.pushbox{margin-top:14px;border-top:1px solid var(--line);padding-top:12px}
.pushbox>summary{cursor:pointer;font-size:13px;color:var(--fg);font-weight:500}
.pushbox .pushbody{padding-top:10px}
.pushbox .pushbulk{display:flex;gap:8px;flex-wrap:wrap;align-items:center;margin-bottom:10px}
.pushbox .pushbulk input{max-width:160px}
.pushbox .pushrows{display:grid;grid-template-columns:repeat(auto-fill,minmax(260px,1fr));gap:8px 12px}
.pushbox .pushrow{display:flex;align-items:center;gap:8px;min-width:0}
.pushbox .pushrow span{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.pushbox .pushrow input{width:110px;flex:none}
/* 16px 是关键：iOS/WebView 聚焦小于 16px 的输入框会自动放大页面 */
input,select,textarea{border:1px solid #d5d9de;border-radius:6px;
padding:7px 10px;font:inherit;font-size:16px;width:100%;min-width:0;
background:#fff;color:#1f2328;-webkit-appearance:none;appearance:none;
-webkit-user-select:text;user-select:text;-webkit-touch-callout:default}
label{display:block;font-size:13px;color:#656d76;margin-bottom:5px}
.grid{display:flex;flex-wrap:wrap;gap:12px;align-items:flex-end}
/* 主题下拉展开撑高本行时，同排设置项保持顶部对齐，不被一起推下去 */
.grid.theme-grid{align-items:flex-start}
.grid>div{min-width:0;flex:1 1 210px}
.grid>div.sm{flex:0 1 170px}
.grid>div.grow{flex:1 1 260px}
.eqrow>div{flex:1 1 0;min-width:0}
.advrow{flex-wrap:nowrap}
.advrow>div.grow{flex:1 1 260px}
.advrow>div.eq{flex:1 1 0;min-width:0}
.advrow label{position:relative;cursor:help}
.advrow label .hint{display:none;position:absolute;left:0;top:100%;z-index:8;
white-space:nowrap;background:#1f2328;color:#fff;font-size:12px;font-weight:400;
padding:5px 8px;border-radius:5px;box-shadow:0 3px 10px rgba(0,0,0,.18)}
.advrow label:hover .hint{display:block}
.stats{display:grid;grid-template-columns:minmax(0,1fr) minmax(0,1fr);gap:10px 12px}
.stat{min-width:0;background:#f7f9fc;border:1px solid #ccd5e0;border-radius:9px;padding:10px 12px}
.stat .k{font-size:12px;color:var(--muted);display:flex;align-items:center;gap:6px}
.stat .k::before{content:"";width:5px;height:5px;border-radius:50%;background:var(--c-run);flex:none}
.stat .v{margin-top:3px;min-width:0;overflow-wrap:anywhere;font-weight:600;font-size:13.5px}
.apis{display:flex;flex-direction:column;gap:8px}
.autoapis{margin-top:12px}
.autoapis>summary{display:flex;align-items:center;gap:8px;padding:10px 12px;cursor:pointer;
 border:1px solid var(--line);border-radius:9px;background:#fbfcfe;
 color:var(--ink);font-size:14px;font-weight:600;list-style:none;
 -webkit-tap-highlight-color:transparent}
.autoapis>summary::-webkit-details-marker{display:none}
.autoapis>summary::before{content:"";flex:none;width:0;height:0;
 border-left:5px solid var(--muted);border-top:4px solid transparent;
 border-bottom:4px solid transparent;transition:transform .15s}
.autoapis[open]>summary::before{transform:rotate(90deg)}
.autoapis>summary .kv{margin-left:auto;font-weight:400}
.autoapis>summary .ca-new{margin-left:auto;flex:none;display:inline-flex;align-items:center;justify-content:center;width:34px;height:34px;padding:0;border-radius:50%;user-select:none;-webkit-user-select:none}
.autoapis>summary .ca-new svg{width:18px;height:18px;flex:none;display:block;stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
.autoapis>.apis{margin-top:8px}
html.theme-dark .autoapis>summary{background:#161b22}
.ca-bar{display:flex;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:10px}
.apis>.ca-editor{margin:8px 0}
.ca-editor{display:flex;flex-direction:column;gap:10px;padding:12px;margin-bottom:12px;
 border:1px solid var(--line);border-radius:9px;background:#fbfcfe}
html.theme-dark .ca-editor{background:#161b22}
.ca-editor #caName::placeholder,.ca-editor #caTags::placeholder{font-size:13px;font-weight:400}
.ca-editor .ca-row{display:flex;gap:10px;flex-wrap:wrap}
.ca-editor .ca-row .ca-field{flex:1 1 170px;min-width:0}
.ca-editor .ca-folders{display:flex;flex-wrap:wrap;gap:8px 16px}
.ca-editor .ca-folder{display:inline-flex;align-items:center;gap:6px;cursor:pointer}
.ca-editor .ca-folder input{width:16px;height:16px;min-width:0;margin:0;padding:0}
.ca-editor .btnrow{display:flex;gap:8px;flex-wrap:wrap;justify-content:flex-end;border-top:1px solid var(--line);padding-top:8px}
.ca-editor .btnrow button{display:inline-flex;align-items:center;justify-content:center;gap:6px}
.ca-editor .btnrow button svg{width:15px;height:15px;flex:none;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
#caCancel{background:#f0f2f5;border-color:#d0d5dd}
html.theme-dark #caCancel{background:#30363d;border-color:#444c56}
.api.ca-api{position:relative;padding-left:34px}
.api.ca-api .ca-drag{position:absolute;left:6px;top:6px;width:22px;height:30px;padding:0;
 border:0;background:transparent;color:var(--muted);cursor:grab;touch-action:none;
 display:flex;align-items:center;justify-content:center;border-radius:5px}
.api.ca-api .ca-drag svg{width:15px;height:15px;fill:currentColor;stroke:none}
.api.ca-api .ca-drag:active{cursor:grabbing;background:rgba(74,99,216,.12)}
/* 拖动动效：拖起悬浮 + 其余行平滑让位 */
.apis.ca-anim{position:relative;user-select:none;-webkit-user-select:none}
.apis.ca-anim .api.ca-api:not(.ca-lift){transition:transform .18s ease}
.api.ca-api.ca-lift{position:relative;z-index:6;border-color:var(--brand);cursor:grabbing;
 box-shadow:0 10px 26px rgba(15,23,42,.22)}
html.theme-dark .api.ca-api.ca-lift{box-shadow:0 10px 26px rgba(0,0,0,.55)}
.api.ca-api.ca-gap{border:1px dashed var(--brand);background:rgba(74,99,216,.07)}
html.theme-dark .api.ca-api.ca-gap{background:rgba(74,99,216,.14)}
.api.ca-api .acts{gap:8px}
.api.ca-api .ca-mbar{display:flex;flex:none;align-items:center;gap:8px}
.api.ca-api .ca-mtag{display:none}
.api.ca-api .note{text-align:left;padding-left:12px}
.api.ca-api .note .ca-tag{font-weight:400;color:var(--ink);white-space:nowrap}
.api.ca-api .acts .ca-edit,.api.ca-api .acts .ca-del{min-height:38px;padding:7px 12px;
 border:1px solid var(--line);border-radius:6px;background:#fff;color:var(--ink);
 font:inherit;line-height:1.2;cursor:pointer}
.api.ca-api .acts .ca-edit:hover{background:#eef1fd;border-color:#4a63d8;color:#3d54c0}
.api.ca-api .acts .ca-del{border-color:#d92d20;color:#d92d20}
.api.ca-api .acts .ca-del:hover{background:#ffe9e6;border-color:#b42318;color:#b42318}
html.theme-dark .api.ca-api .acts .ca-edit,html.theme-dark .api.ca-api .acts .ca-del{background:#21262d}
html.theme-dark .api.ca-api .acts .ca-del{background:#2a1618;border-color:#ff8a80;color:#ff8a80}
html.theme-dark .api.ca-api .acts .ca-del:hover{background:#3a1e1e;border-color:#ff8a80}
#tasklist,#zlist{display:flex;flex-direction:column;gap:12px}
#tasklist>#tformbox,#zlist>#zformbox{margin-top:0}
.api{display:flex;flex-wrap:wrap;align-items:center;gap:6px 10px;
padding:11px 13px;border:1px solid #ccd5e0;border-radius:9px;background:#fbfcfe;
min-width:0;transition:border-color .15s,background .15s}
.api:hover{border-color:#aebccd;background:#f8fafd}
.api .name{min-width:0;flex:1 1 auto;overflow:hidden;text-overflow:ellipsis;
white-space:nowrap}
.api .num{flex:none;color:#656d76;font-size:13px;white-space:nowrap}
/* 接口名 /文件夹 的灰色底：加深并做成与右侧按钮同高、同圆角 */
.api .name code{display:inline-flex;align-items:center;min-height:38px;padding:0 12px;
border-radius:6px;background:#f1f3f5;font-weight:700;vertical-align:middle}
.api .acts{display:flex;flex:none;flex-wrap:nowrap;align-items:center;gap:8px;min-width:0}
/* The link used to be a stretched flex item, so its text sat at the top while
   the button's label was vertically centred. Give it the same box height and
   centre its text, so both labels share one baseline. */
.api .acts a{display:inline-flex;align-items:center;min-height:38px;
font:inherit;line-height:1.2;white-space:nowrap}
.api .acts button{min-height:38px;line-height:1.2}
/* 预览入口做成与其他 API 按钮一致的描边按钮 */
.api .acts a.pv{border:1px solid var(--brand);background:#fff;border-radius:6px;
 color:var(--brand);padding:7px 12px;cursor:pointer}
.api .acts a.pv:hover{background:#eaf0ff}
/* API 按钮图标：默认（电脑端）隐藏，手机端媒体查询里显示 */
.api .acts .ai,.api .acts .ac{display:none}
.api .tacts{flex:1 1 100%;flex-wrap:wrap}
.api .tacts button{flex:0 1 auto}
/* 任务按钮状态化：颜色 + 图标双重编码 */
.api .acts.tacts button{display:inline-flex;align-items:center;gap:5px}
.api .acts.tacts button .ai{display:block;width:16px;height:16px;flex:none}
.api .acts.tacts button[data-act=edit],.api .acts.tacts button[data-act=log]{border-color:currentColor}
.api .acts.tacts button.tgreen{background:#fff;border-color:#1a7f37;color:#1a7f37}
.api .acts.tacts button.tblue{background:#fff;border-color:#4a63d8;color:#4a63d8}
.api .acts.tacts button.tred{background:#fff;border-color:#d92d20;color:#d92d20}
.api .acts.tacts button.torange{background:#fff;border-color:#d97706;color:#d97706}
.api .acts.tacts button.tredol{color:#d92d20;border-color:currentColor;background:#fff}
.api .acts.tacts button:disabled{opacity:.42;cursor:not-allowed}
.api .acts.tacts button.tblue:disabled{opacity:.92;cursor:default}
.api .acts.tacts button.tgreen:hover{background:#eaf5ee;border-color:#146c2e;color:#146c2e}
.api .acts.tacts button.tblue:hover{background:#eef1fd;border-color:#3d54c0;color:#3d54c0}
.api .acts.tacts button.tred:hover{background:#ffe9e6;border-color:#b42318;color:#b42318}
.api .acts.tacts button.torange:hover{background:#fdf0e3;border-color:#b45309;color:#b45309}
.api .acts.tacts button.tredol:hover{background:#ffe9e6;border-color:currentColor}
.api .note{flex:1 1 100%;font-size:12.5px;overflow-wrap:anywhere}
.cpbox{flex:1 1 100%;-webkit-user-select:text;user-select:text;-webkit-touch-callout:default}
button{border:1px solid #d5d9de;background:#fff;border-radius:6px;padding:7px 12px;
cursor:pointer;font:inherit;color:#1f2328;white-space:nowrap;max-width:100%}
button.primary{background:#4a63d8;border-color:#4a63d8;color:#fff;font-weight:500}
button.primary:hover{background:#3d54c0}
button.danger{color:#b42318;border-color:#f3c3bd;background:#fff5f4}
button.danger:hover{background:#ffe9e6;border-color:#e8a49b}
button:hover{border-color:#9aa4b2}
.meta{color:#656d76;font-size:13px;margin:6px 0 0;overflow-wrap:anywhere}
.ok{color:#1a7f37}.warn{color:#b42318}
#msg{margin-top:12px;font-size:13px;min-height:18px;overflow-wrap:anywhere}
#msg:empty{display:none}
.cfgmsg{display:none;margin-top:10px;padding:9px 12px;border-radius:8px;font-size:13px;line-height:1.5;overflow-wrap:anywhere}
.cfgmsg.show{display:block}
#checkmsg{white-space:pre-line}
#save,#reload,#consistency{display:inline-flex;align-items:center;justify-content:center;gap:6px}
#save>svg,#reload>svg,#consistency>svg{display:none;width:15px;height:15px;flex:none;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
@media(min-width:901px){#save>svg,#reload>svg,#consistency>svg{display:block}}
.chkicon{display:inline-flex;width:17px;height:17px;flex:none;align-items:center;justify-content:center;
border-radius:3px;cursor:pointer;vertical-align:middle;margin-left:6px}
.chkicon svg{stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
.chkicon svg circle{fill:currentColor}
.chkicon:hover{background:rgba(127,127,127,.12)}
#consistency{display:inline-flex;align-items:center;vertical-align:middle}
#consistency.c-ok{color:#1a7f37}
#consistency.c-bad{color:#b42318}
html.theme-dark #consistency.c-ok{color:#3fb950}
html.theme-dark #consistency.c-bad{color:#f85149}
.cfgmsg.warn{background:#fff1f0;border:1px solid #ffccc7;color:#b42318}
.cfgmsg.ok{background:#eefbf3;border:1px solid #b7ebc8;color:#1a7f37}
.kv{color:#656d76;font-size:13px;overflow-wrap:anywhere}
.badge{display:inline-block;padding:1px 7px;border-radius:10px;font-size:12px;
background:#eef1f6;color:#4a5361}
/* 任务卡片里的目标分类/循环时间徽章：胶囊改圆角矩形 */
#tasklist .badge,#zlist .badge{border-radius:5px}
/* 任务卡片除标题（任务名 b）外，其余文字不加粗 */
#tasklist .badge,#zlist .badge,#tasklist .note,#zlist .note,
#tasklist .acts.tacts button,#zlist .acts.tacts button{font-weight:400}
/* 电脑端任务卡片字号整体加大一号（手机端不在此媒体查询内，不受影响） */
@media(min-width:641px){
 #tasklist .api .name,#zlist .api .name{font-size:15px}
 #tasklist .api .badge,#zlist .api .badge{font-size:13px}
 #tasklist .api .note,#zlist .api .note{font-size:13.5px}
 #tasklist .api .acts.tacts button,#zlist .api .acts.tacts button{font-size:15px}
}
.fbar{height:8px;background:#eef1f6;border-radius:6px;overflow:hidden;margin:12px 0 8px}
.fbar>i{display:block;height:100%;width:0;background:#4a63d8;transition:width .3s}
.flog{max-height:170px;overflow:auto;background:#f6f8fa;border:1px solid #ccd5e0;
border-radius:8px;padding:9px 11px;font:12px/1.65 ui-monospace,SFMono-Regular,Consolas,monospace;
color:#4a5361;white-space:pre-wrap;word-break:break-all;margin-top:10px}
.frow{display:flex;flex-wrap:wrap;align-items:center;gap:8px;margin-top:12px}
#tnew,#znew,#tsave,#tcancel,#zsave,#zcancel{display:inline-flex;align-items:center;justify-content:center;gap:6px}
#tnew svg,#znew svg,#tsave svg,#tcancel svg,#zsave svg,#zcancel svg{width:15px;height:15px;flex:none;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
#tcancel,#zcancel{background:#f0f2f5;border-color:#d0d5dd}
html.theme-dark #tcancel,html.theme-dark #zcancel{background:#30363d;border-color:#444c56}
.fstatus{font-size:13px;color:#656d76;min-width:0;overflow-wrap:anywhere}
#tformbox>summary{color:var(--c-wall);font-weight:600}
#tformbox[open]>summary{margin-bottom:14px}
#tformbox{background:#fff;border:1px dashed #c8a578;border-radius:10px;padding:12px 14px}
#zformbox>summary{color:var(--c-zip);font-weight:600}
#zformbox[open]>summary{margin-bottom:14px}
#zformbox{background:#fff;border:1px dashed #9cc7aa;border-radius:10px;padding:12px 14px}
#zformbox .sec{color:#1c7a4d;background:#eafaf1}
.zpath input{font-size:16px}
/* Task editor: table-style sections with compact checkbox groups */
.sec{font-size:12px;font-weight:700;color:#8a5a2b;letter-spacing:.02em;
margin:16px 0 7px;padding:4px 9px;display:inline-block;
background:#fff4ea;border-radius:6px}
.sec:first-child{margin-top:0}
.filterrow{display:flex;flex-wrap:wrap;gap:0 28px}
.filterrow>div{flex:1 1 240px;min-width:0}
.opts{display:flex;flex-wrap:wrap;gap:6px 14px}
.opts label{display:inline-flex;align-items:center;gap:4px;margin:0;
font-size:14px;color:#1f2328;white-space:nowrap}
/* The global `input{appearance:none}` rule leaves native checkboxes blank in
   the fnOS WebView, so they look unselectable. Draw our own box + tick: the
   toggle itself is native, only the visual is ours, so it works everywhere. */
.opts input[type=checkbox],.ca-editor .ca-folder input[type=checkbox]{-webkit-appearance:none;appearance:none;
width:17px;height:17px;flex:none;min-width:0;margin:0;padding:0;
border:1.5px solid #c2c8d0;border-radius:4px;background-color:#fff;
background-repeat:no-repeat;background-position:center;background-size:14px 14px;
cursor:pointer;vertical-align:middle}
.opts input[type=checkbox]:checked,.ca-editor .ca-folder input[type=checkbox]:checked{background-color:#4a63d8;border-color:#4a63d8;
background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 16 16'%3E%3Cpath d='M3 8.5l3 3 7-7' fill='none' stroke='%23fff' stroke-width='2.5' stroke-linecap='round' stroke-linejoin='round'/%3E%3C/svg%3E")}
.opts input[type=checkbox]:disabled,.ca-editor .ca-folder input[type=checkbox]:disabled{opacity:.4;cursor:not-allowed}
.opts label.off{color:#a0a6ad}
/* 设置页开关：保留原生 checkbox 语义，视觉做成滑动开关 */
.cleanup-row{padding:12px 14px;border:1px solid #c8d0da;border-radius:12px;background:#fff}
.cleanup-row label{display:inline-flex;align-items:center;gap:8px;margin-bottom:0;
font-size:15px;font-weight:600;color:#1f2328;cursor:pointer}
.cleanup-row .kv{display:block;margin-top:5px}
.cleanup-row input[type=checkbox]{-webkit-appearance:none;appearance:none;
position:relative;width:42px;height:24px;flex:none;min-width:0;margin:0;padding:0;
border:2px solid #6e7580;border-radius:12px;background:#eef0f3;
cursor:pointer;vertical-align:middle;transition:background .15s,border-color .15s}
.cleanup-row input[type=checkbox]::before{content:"";position:absolute;top:2px;left:3px;
width:16px;height:16px;border-radius:50%;background:#6e7580;
transition:transform .15s,background .15s}
.cleanup-row input[type=checkbox]:checked{background:#4a63d8;border-color:#4a63d8}
.cleanup-row input[type=checkbox]:checked::before{transform:translateX(14px);background:#fff}
.cleanup-row input[type=checkbox]:disabled{opacity:.4;cursor:not-allowed}
/* 循环模式：开始前清空 + 执行时刻 + 周几 三项同排、同高控件 */
.sched{display:flex;flex-wrap:wrap;gap:12px 16px;align-items:flex-end}
.sched .sf{flex:1 1 0;min-width:0}
.sched .sf.week{flex:2 1 0}   /* 周几按钮多，占两份以免折行 */
.sched .sf>label{white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
/* 清空项做成与输入框同高的勾选框，保持三项视觉一致 */
.sched .clrbox{height:38px;box-sizing:border-box;align-items:center;padding:0 10px;
border:1px solid #d5d9de;border-radius:6px;background:#fff}
.sched .clrbox label{white-space:nowrap}
#day_box,#z_day_box{gap:6px}
#day_box label,#z_day_box label{position:relative;padding:0;border:0;background:none;
height:38px;min-width:38px;justify-content:center}
#day_box label span,#z_day_box label span{display:inline-flex;align-items:center;justify-content:center;
height:38px;min-width:38px;padding:0 11px;box-sizing:border-box;
border:1px solid #d5d9de;border-radius:7px;background:#fff;
font-size:14px;color:#4a5361;transition:background .15s,border-color .15s,color .15s}
#day_box label:hover span,#z_day_box label:hover span{border-color:#9aa4b2}
#day_box input:checked+span{background:#4a63d8;border-color:#4a63d8;color:#fff}
#z_day_box input:checked+span{background:var(--c-zip);border-color:var(--c-zip);color:#fff}
#day_box input[type=checkbox],#z_day_box input[type=checkbox]{position:absolute;inset:0;width:100%;height:100%;
margin:0;border:0;background:none;opacity:0;cursor:pointer;z-index:1}
.apikeybox{border:1px solid #d9b892;border-radius:10px;
padding:12px 14px;margin-bottom:14px;background:#fffaf5}
.apikeybox .frow{margin-top:6px}
.apikeybox input[type=password]{flex:1 1 240px}
.apikeybox input::placeholder{font-size:12px}
.apikeybox input::-webkit-input-placeholder{font-size:12px}
#keysave{display:inline-flex;align-items:center;gap:6px}
#keysave svg{width:14px;height:14px;stroke:currentColor;fill:none;stroke-width:1.8;
  stroke-linecap:round;stroke-linejoin:round}
.keydot{display:inline-block;width:8px;height:8px;border-radius:50%;margin-left:6px;
  vertical-align:middle;background:#b42318}
.keydot.on{background:#1a7f37}
.badge.on{background:#eefbf3;color:#1a7f37}
.badge.off{background:#fff1f0;color:#b42318}
/* select 已并入上方 input,select,textarea 规则（16px 防聚焦放大），此处保留下拉箭头 */
select{-webkit-appearance:none;appearance:none;
background-image:url("data:image/svg+xml,%3Csvg xmlns='http://www.w3.org/2000/svg' width='10' height='6'%3E%3Cpath d='M1 1l4 4 4-4' stroke='%23656d76' fill='none'/%3E%3C/svg%3E");
background-repeat:no-repeat;background-position:right 10px center;padding-right:28px}
/* 主题模式：标题与下拉同一行，字体与“清理自传图副本”一致 */
.theme-row{display:flex;align-items:flex-start;gap:12px;margin-top:14px}
.theme-row label{flex:none;font-size:15px;font-weight:600;color:#1f2328;
  margin-bottom:0;white-space:nowrap;padding-top:11px}
.theme-row .tset{flex:0 1 210px;width:210px;min-width:0}
/* 主题模式下拉：三个圆角矩形选项 */
.tset{width:100%}
.tcur{position:relative;border:1px solid #d5d9de;border-radius:6px;padding:7px 28px 7px 10px;
background:#fff;color:#1f2328;font-size:16px;line-height:1.6;cursor:pointer}
.tcur::after{content:"";position:absolute;right:12px;top:50%;width:7px;height:7px;
border-right:1.8px solid #656d76;border-bottom:1.8px solid #656d76;
transform:translateY(-70%) rotate(45deg);pointer-events:none}
/* 普通文档流：展开时把下方内容顺延，不遮挡按钮；同排项由 .theme-grid 顶部对齐兜底 */
.topts{display:none;margin-top:4px;padding:0;background:#f5f7fa;
border:1px solid var(--line);border-radius:10px;overflow:hidden}
.tset.open .topts{display:block}
.topt{border-radius:9px;padding:7px 9px;cursor:pointer;font-size:15px;color:var(--ink)}
.topt:hover,.topt.on{background:#e4ebfa;color:#2a4a9a;border-radius:0}
/* In-page preview: a new window is blocked by the fnOS App WebView, so show
   the image in a lightbox inside this iframe instead. */
#pv{position:fixed;top:0;left:0;right:0;bottom:0;inset:0;z-index:9999;
display:flex;align-items:center;justify-content:center;padding:14px;
background:rgba(20,24,30,.74)}
#pv .card{position:relative;background:#fff;border-radius:12px;width:100%;max-width:728px;
max-height:100%;display:flex;flex-direction:column;overflow:hidden;padding:0;
margin:0;border:0}
#pv .bar{display:flex;align-items:center;justify-content:space-between;gap:10px;
padding:10px 14px;border-bottom:1px solid rgba(0,0,0,.06);font-size:14px;min-width:0;
position:absolute;top:0;left:0;right:0;z-index:4;
background:rgba(255,255,255,.30);-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
#pv .bar span{flex:1 1 auto;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
#pv .bar button{display:inline-flex;align-items:center;justify-content:center;flex:none;padding:0;width:30px;height:30px}
#pv .bar button svg{width:16px;height:16px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
#pv .body{flex:1 1 auto;min-height:140px;display:flex;align-items:center;
justify-content:center;padding:0;background:#f5f7fa;overflow:auto;position:relative}
#pv .frame{position:relative;display:block;width:100%;max-width:100%;line-height:0;overflow:hidden}
#pv img{display:block;width:calc(100% + 2px);max-width:none;height:auto;margin-left:-1px;object-fit:contain;touch-action:pan-y}
/* 图片角标：最近下载左上、关闭右上、图片ID左下、x/xx 右下；挂在 bwrap（滚动容器之外），滚动时静止 */
#pv .bwrap #pvTitle,#pv .bwrap #pvId,#pv .bwrap #pvIdx{position:absolute;z-index:2;line-height:1;
padding:4px 8px;border-radius:10px;font-size:13px;font-weight:400;
background:rgba(255,255,255,.45);color:#fff;pointer-events:none;user-select:none;
-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
#pv .bwrap #pvTitle{top:8px;left:8px}
#pv .bwrap #pvId{bottom:8px;left:8px}
#pv .bwrap #pvIdx{bottom:8px;right:8px;pointer-events:auto;cursor:pointer}
#pv .bwrap #pvIdx:hover{background:rgba(255,255,255,.78)}
/* 关闭按钮：右上角角标 */
#pv .bwrap #pvX{position:absolute;right:8px;top:8px;z-index:5;
display:inline-flex;align-items:center;justify-content:center;padding:0;
width:30px;height:30px;border:0;border-radius:50%;
background:rgba(255,255,255,.45);color:#fff;cursor:pointer;
-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
#pv .bwrap #pvX svg{width:16px;height:16px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
/* 深色模式：角标回深色底白字 */
html.theme-dark #pv .bwrap #pvTitle,html.theme-dark #pv .bwrap #pvId,html.theme-dark #pv .bwrap #pvIdx,
html.theme-dark #pv .bwrap #pvX{background:rgba(20,24,30,.45);color:#fff}
html.theme-dark #pv .bwrap #pvIdx:hover{background:rgba(40,48,58,.82)}
#pv .pvn{display:none;position:absolute;top:50%;transform:translateY(-50%);z-index:3;
width:44px;height:44px;padding:0;align-items:center;justify-content:center;border-radius:50%;
background:rgba(255,255,255,.45);border:0;color:#fff;cursor:pointer;
-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
#pv .pvn:hover{background:rgba(255,255,255,.72)}
#pv .pvn svg{width:24px;height:24px;stroke:currentColor;fill:none;stroke-width:2;stroke-linecap:round;stroke-linejoin:round}
#pv .pvn.prev{left:14px}
#pv .pvn.next{right:14px}
@media(min-width:901px){#pv .pvn{display:inline-flex}}
#pv .err{color:#b42318;font-size:13px;overflow-wrap:anywhere;padding:8px}
#pv .foot{display:flex;flex-wrap:wrap;align-items:center;justify-content:center;gap:28px;
padding:10px 14px;border-top:1px solid rgba(0,0,0,.06);
position:absolute;bottom:0;left:0;right:0;z-index:4;
background:rgba(255,255,255,.30);-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
#pv .foot .u{flex:1 1 100%;font-size:12px;color:#656d76;overflow-wrap:anywhere}
/* delete confirmation with "don't remind again" */
#pv .cfm{position:absolute;inset:0;z-index:10;display:flex;align-items:center;
justify-content:center;padding:18px;background:rgba(20,24,30,.55)}
#pv .cfm .cfmcard{background:#fff;border-radius:12px;width:100%;max-width:340px;
padding:18px 18px 16px;box-shadow:0 10px 30px rgba(0,0,0,.25)}
#pv .cfm .cfmt{font-size:15px;font-weight:650;color:#1f2328;margin-bottom:8px}
#pv .cfm .cfmd{font-size:13px;line-height:1.6;color:#4a5361;overflow-wrap:anywhere;white-space:pre-line}
#pv .cfm .cfmk{display:flex;align-items:center;gap:8px;margin-top:14px;font-size:14px;color:#1f2328;cursor:pointer}
#pv .cfm .cfmk input{width:16px;height:16px;min-width:0;margin:0;padding:0;
-webkit-appearance:checkbox;appearance:checkbox;accent-color:#4a63d8}
#pv .cfm .cfmact{display:flex;justify-content:flex-end;gap:8px;margin-top:16px}
/* 坏图提示：电脑端保持三按钮竖排，手机端才改一排；标题居中、卡片不透明 */
#pv #pvBadBox .cfmact{flex-direction:column}
#pv #pvBadBox .cfmact button{width:100%;padding:9px 12px;font-size:13px}
@media(max-width:900px){
 #pv #pvBadBox .cfmact{flex-direction:row}
 #pv #pvBadBox .cfmact button{width:auto;padding:8px 12px}
}
#pv #pvBadBox{align-items:center;justify-content:center}
#pv #pvBadBox .cfmt,#pv #pvBadBox .cfmd{text-align:center}
#pv #pvBadBox .cfmact{justify-content:center}
/* 预览通用提示框（pvAsk）：标题/说明/按钮/卡片同样居中 */
#pv #pvCfm{align-items:center;justify-content:center}
#pv #pvCfm .cfmt,#pv #pvCfm .cfmd{text-align:center}
#pv #pvCfm .cfmact{justify-content:center}
/* 坏图提示按钮文字：电脑端保持原样，手机端显示短文字 */
#pv #pvBadBox .cfmact button .bt-mini{display:none}
@media(max-width:900px){
 #pv #pvBadBox .cfmact button .bt-full{display:none}
 #pv #pvBadBox .cfmact button .bt-mini{display:inline}
}
#pv .cfm .mv-sel{margin-top:14px}
#pv .cfm .jnum{width:100%;margin-top:14px;padding:9px 10px;border:1px solid var(--line);border-radius:8px;background:#fff;color:#1f2328;font-size:15px;box-sizing:border-box;-webkit-appearance:none;appearance:none}
html.theme-dark #pv .cfm .jnum{background:#21262d;border-color:#30363d;color:var(--ink)}
/* 图片信息浮层：卡片贴底栏上方、半透明、三行信息居中 */
#pv #pvInfoBox{align-items:flex-end;background:transparent;padding:0}
/* 底边距由状态类给出：窗口预览 / 电脑全屏(底栏 81px) 分开，避免与底栏重叠 */
#pv #pvInfoBox .cfmcard{background:rgba(255,255,255,.30);padding:12px 16px;max-width:230px}
#pv:not(.full) #pvInfoBox .cfmcard{margin-bottom:76px}
#pv.full #pvInfoBox .cfmcard{margin-bottom:96px}
#pv #pvInfoBox .cfmd{text-align:center;font-size:13px;line-height:1.45;color:#fff}
html.theme-dark #pv #pvInfoBox .cfmcard{background:rgba(22,27,34,.55)}
/* 手机端图片信息卡片：宽、高各再减 10% */
@media(max-width:900px){
 #pv #pvInfoBox .cfmcard{max-width:166px;padding:8px 13px}
 #pv #pvInfoBox .cfmd{font-size:12px;line-height:1.28}
 /* 旋转态浮层整张跟着转：底边距清空，卡片才能贴到旋转后的图片底边 */
 #pv.rot90 #pvInfoBox .cfmcard,#pv.rot270 #pvInfoBox .cfmcard{margin-bottom:0}
}
/* 全屏看图：铺满整个 WebView/iframe，不依赖浏览器 Fullscreen API（iframe 内常被拦截） */
#pv.full{padding:0;background:#f5f7fa}
#pv.full .card{max-width:none;width:100%;height:100%;max-height:none;border:0;border-radius:0}
#pv.full .bar{position:absolute;top:0;left:0;right:0;z-index:4;
background:rgba(255,255,255,.30);border-bottom-color:rgba(0,0,0,.06)}
#pv.full .bar span{color:var(--ink)}
#pv.full .body{background:#f5f7fa;padding:0}
#pv.full .frame{display:inline-block;width:auto;max-width:100%;overflow:visible}
#pv.full img{width:auto;height:auto;max-width:100vw;max-height:100vh;margin-left:0}
#pv.full .foot{position:absolute;bottom:0;left:0;right:0;z-index:4;
background:rgba(255,255,255,.30);border-top-color:rgba(0,0,0,.06)}
@media(max-width:900px){
 .layout{flex-direction:column;align-items:stretch;height:100vh;height:100dvh;margin:0;
  padding:8px 8px calc(67px + env(safe-area-inset-bottom,0px));gap:12px}
 /* 手机端：左侧容器不占空间（side 为 fixed 底栏宿主，魔术师按钮 fixed 悬浮） */
 .leftcol{width:100%;flex:none;height:0;max-height:none;display:block}
 /* 手机端移除顶部品牌卡片：side 仅作 fixed 底栏的宿主，压成零高度透明容器（不能 display:none，否则底栏一起消失） */
 .side{width:100%;flex:none;height:0;max-height:none;overflow:visible;position:static;padding:0;
  border:0;border-radius:0;box-shadow:none;background:transparent}
 /* 关键：锁定主区宽度=视口减去 padding，避免被卡片内长文本 min-content 撑破屏幕 */
 /* 高度改用 flex 传递（不再依赖 height:auto + 百分比）：让 panel 撑满主区，
    卡片 max-height:100% 与正文 .help-body/.card-body 的滚动才能生效 */
 .main{flex:1;min-height:0;height:auto;width:100%;min-width:0;display:flex;flex-direction:column}
 .panel.on{flex:1;min-height:0;height:auto}
 .brand{display:none}
 /* 手机端去掉每个内容页最外层大卡片样式（白底/边框/圆角/阴影），内容直接铺在页面背景上；
    内部 .stat/.api 等自带背景不受影响。用高特异性覆盖其后的深色模式 .card 规则 */
 .main>.panel>.card{background:transparent;border:0;border-radius:0;box-shadow:none}
 .main>.panel>.card h2{background:transparent;border-bottom:0;padding:2px 10px 10px}
 .theme-icon{right:10px;top:calc(50% - 4px)}
 .card-body{padding-left:10px;padding-right:10px}
 html.theme-dark .main>.panel>.card,html.theme-dark .main>.panel>.card h2{background:transparent}
 /* 手机 App 式底部标签栏：图标在上、文字在下，5 项均分，固定在视口底部 */
 .nav{position:fixed;left:0;right:0;bottom:-10px;z-index:100;flex-direction:row;gap:2px;
  overflow:visible;padding:6px 4px calc(6px + env(safe-area-inset-bottom,0px));
  background:#fff;border-top:1px solid var(--line);border-radius:0;
  box-shadow:0 -2px 12px rgba(31,35,40,.06)}
 .nav a{flex:1 1 0;min-width:0;flex-direction:column;align-items:center;justify-content:center;
  gap:3px;padding:5px 2px;font-size:11px;border-radius:9px;white-space:nowrap}
 .nav a svg{width:24px;height:24px}
 /* 手机端：使用说明并入设置页，隐藏独立导航标签 */
 .nav a[data-p="help"]{display:none}
 /* 使用说明折叠块（原生 details，默认收起，内容点击展开） */
 .m-help{display:block;margin-top:16px;border:1px solid #c8d0da;border-radius:12px;background:#fff;overflow:hidden}
 .m-help>summary{list-style:none;cursor:pointer;display:flex;align-items:center;gap:9px;
  padding:13px 14px;font-size:14px;font-weight:600;color:var(--ink);user-select:none;-webkit-tap-highlight-color:transparent;outline:none}
 .m-help>summary::-webkit-details-marker{display:none}
 .m-help>summary::after{content:"";margin-left:auto;width:8px;height:8px;
  border-right:2px solid #8b949e;border-bottom:2px solid #8b949e;
  transform:rotate(45deg);transition:transform .18s}
 .m-help[open]>summary::after{transform:rotate(225deg)}
 .m-help>summary:focus,.m-help>summary:active{background:transparent;outline:none}
 .m-help .help-body{padding:4px 14px 14px;overflow:visible}
 /* 手机端竖屏看图：以图片区高度铺满为基准等比缩放（长图一屏看全，宽度自适应不裁切）；旋转态另有规则 */
 #pv.full:not(.rot90):not(.rot270):not(.rot180) .frame{display:flex;align-items:center;justify-content:center;
  width:100%;height:100%;max-width:none;max-height:none}
 #pv.full:not(.rot90):not(.rot270):not(.rot180) img{width:auto;height:auto;
  max-width:100%;max-height:100%;margin-left:0;object-fit:contain}
}
@media(max-width:640px){
 .wrap{margin:16px auto 40px;padding:0 12px}
 .card-body,.help-body{padding:12px 10px 16px}
 /* 手机端聚合接口文件夹选项：固定每行 3 个，选框上下对齐 */
 .ca-editor .ca-folders{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px 8px}
 .ca-editor .ca-folder{min-width:0;white-space:nowrap}
 .ca-editor .ca-folder input{flex:none;width:16px;height:16px}
 h1{font-size:19px}
 .grid>div,.grid>div.sm,.grid>div.grow{flex:1 1 100%}
 .grid>.btnrow{flex:1 1 100%!important;min-width:0!important;gap:6px}
 .grid>.btnrow button{flex:1 1 0;min-width:0;padding-left:5px;padding-right:5px}
 .grid>.btnrow .chkicon{margin-left:3px}
 .cleanup-row label{display:flex;justify-content:space-between;align-items:center;width:100%}
 .cleanup-row .kv{text-align:left}
 .theme-row{gap:8px}
 .theme-row .tset{flex:0 1 160px;width:160px;margin-left:auto}
 .sched .sf,.sched .sf.week{flex:1 1 100%}
 .advrow{flex-wrap:wrap}
 .advrow>div.grow{flex:1 1 100%}
 .advrow>div.eq{flex:1 1 45%}
 .stats{gap:10px 12px}
 .api{gap:6px 8px;max-width:100%}
 .api .name{max-width:100%;min-width:0}
 .api .name code{min-height:32px}
 /* 手机端聚合接口：接口名去掉灰底，第一行下边加分割线 */
 .api.ca-api .name code{background:transparent}
 html.theme-dark .api.ca-api .name code{background:transparent}
 .api.ca-api .ca-mbar{border-top:1px solid var(--line);padding-top:8px}
 .api .name .badge{max-width:100%;overflow:hidden;text-overflow:ellipsis;white-space:nowrap;vertical-align:bottom}
 .api .note{max-width:100%;min-width:0}
 .api .acts{max-width:100%}
 .frow>*{max-width:100%}
 .frow input{flex:1 1 140px;width:auto;min-width:0}
 .apikeybox .frow{flex-wrap:nowrap}
 .apikeybox .frow input{flex:1 1 auto;min-width:0;margin-left:-5px}
 #keysave{flex:none;margin-right:-5px}
 .api .acts:not(.tacts){flex:none;justify-content:flex-end;gap:6px}
 .api .acts:not(.tacts) button,.api .acts a.pv{display:inline-flex;align-items:center;justify-content:center;width:32px;height:32px;min-height:32px;padding:0}
 .api .acts.tacts{flex:1 1 100%;flex-wrap:nowrap;justify-content:space-between;gap:6px}
 .api .acts.tacts button{display:inline-flex;align-items:center;justify-content:center;flex:1 1 0;min-width:0;height:30px;min-height:30px;padding:0 3px;gap:2px;font-size:11px}
 .api .acts .at{display:none}
 /* 聚合接口按钮与单文件夹接口同款：32×32 纯图标按钮 */
 .api.ca-api .acts .ca-edit,.api.ca-api .acts .ca-del,.api.ca-api .acts a.pv,.api.ca-api .acts button.cp{width:32px;height:32px;min-height:32px;padding:0}
 .api.ca-api{padding-left:30px}
 .api.ca-api .ca-drag{top:8px;left:4px}
 .api.ca-api .acts{margin-left:auto}
 /* 手机端三行：名称/张数 → 标签/按钮 → 已聚合 */
 .api.ca-api .ca-mbar{flex:1 1 100%;justify-content:space-between;margin-left:0;min-width:0}
 .api.ca-api .ca-mtag{display:inline;font-weight:400;padding-left:0}
 .api.ca-api .ca-dtag,.api.ca-api .ca-dsep{display:none}
 /* 手机端三处文字与分割线左对齐：去掉接口名/已聚合的左缩进 */
 .api.ca-api .name code{padding-left:0}
 .api.ca-api .note{padding-left:0}
 .api .acts.tacts .at{display:inline;white-space:nowrap}
 .api .acts .ai{display:block;width:15px;height:15px}
 .api .acts.tacts button .ai{width:15px;height:15px}
 .api .acts .copied .ai{display:none}
 .api .acts .copied .ac{display:block;width:18px;height:18px}
 .cp-toast{position:fixed;left:50%;top:50%;transform:translate(-50%,-50%);z-index:10010;
  background:rgba(28,32,40,.94);color:#fff;padding:12px 22px;border-radius:10px;
  font-size:14px;line-height:1.4;white-space:nowrap;pointer-events:none;
  opacity:0;transition:opacity .2s}
 .cp-toast.on{opacity:1}
 /* 预览弹层：全屏/关闭紧挨右上、底部按钮居中；全屏高度用 dvh 避开手机地址栏 */
 #pv .bar span{flex:1 1 auto}
 #pvFull{transform:translateX(-2px)}
 #pv .foot{justify-content:center}
 #pv.full{--pvBot:81px}
 #pv.full .foot{height:var(--pvBot);padding-bottom:40px}
 #pv.full .body{position:absolute;top:0;bottom:var(--pvBot);left:0;right:0;padding:0}
 #pv.full img{width:auto;height:auto;max-width:100vw;max-height:100dvh;margin-left:0}
}
/* 深色模式：由设置中的主题模式控制（auto 跟随系统 / light / dark） */
html.theme-dark{color-scheme:dark;
 --brand:#6a83f0;--ink:#e6edf3;--muted:#8b949e;--line:#30363d;
 --c-run:#4a9bff;--c-set:#2ec4b6;--c-api:#9b83ff;--c-wall:#f0904a;--c-zip:#4fc08d;--c-help:#9aa4b2}
html.theme-dark body{background:#0d1117}
html.theme-dark .side,html.theme-dark .card,html.theme-dark .card h2,html.theme-dark .help-summary,html.theme-dark #tformbox,html.theme-dark #zformbox,
html.theme-dark .sched .clrbox,html.theme-dark #day_box label span,html.theme-dark #z_day_box label span,html.theme-dark #pv .card,html.theme-dark #pv .cfm .cfmcard{background:#161b22}
html.theme-dark .side,html.theme-dark .card{box-shadow:none}
html.theme-dark .brand b,html.theme-dark .opts label,html.theme-dark #pv .cfm .cfmt,html.theme-dark #pv .cfm .cfmk{color:var(--ink)}
html.theme-dark .nav{background:#161b22;border-top-color:#30363d;box-shadow:none}
html.theme-dark .nav a{color:#8b949e}
html.theme-dark .nav a:hover{background:#21262d;color:var(--ink)}
html.theme-dark .nav a.on{background:#1f2a4a;color:var(--brand)}
html.theme-dark .head{background:linear-gradient(120deg,#2f3f7a,#3a4a8f)}
html.theme-dark code{background:#21262d}
html.theme-dark .api .name code{background:#21262d;color:var(--ink)}
html.theme-dark a{color:#6a9fd8}
html.theme-dark .api .acts a.pv{background:#21262d;border-color:var(--brand);color:var(--brand)}
html.theme-dark .api .acts a.pv:hover{background:#1f2a4a}
html.theme-dark .api .acts.tacts button.tgreen{background:#12261a;border-color:#2a6e48;color:#5ddb92}
html.theme-dark .api .acts.tacts button.tblue{background:#1f2a4a;border-color:#4a63d8;color:#8ab4ff}
html.theme-dark .api .acts.tacts button.tred{background:#2a1618;border-color:#8a4a44;color:#ff8a80}
html.theme-dark .api .acts.tacts button.torange{background:#2b1f10;border-color:#8a5a20;color:#f0a868}
html.theme-dark .api .acts.tacts button.tredol{background:#2a1618;border-color:currentColor;color:#ff8a80}
html.theme-dark .api .acts.tacts button.tgreen:hover{background:#1a3524;border-color:#5ddb92}
html.theme-dark .api .acts.tacts button.tblue:hover{background:#2a3a6a;border-color:#8ab4ff}
html.theme-dark .api .acts.tacts button.tred:hover{background:#3a1e1e;border-color:#ff8a80}
html.theme-dark .api .acts.tacts button.torange:hover{background:#3a2a14;border-color:#f0a868}
html.theme-dark input,html.theme-dark select,html.theme-dark textarea{background:#0d1117;border-color:#30363d;color:var(--ink)}
html.theme-dark label,html.theme-dark .meta,html.theme-dark .kv,html.theme-dark .fstatus,html.theme-dark .api .num,html.theme-dark #pv .foot .u{color:var(--muted)}
html.theme-dark .stat,html.theme-dark .api,html.theme-dark .flog{background:#1c2128;border-color:#4a525c}
html.theme-dark .badge,html.theme-dark .fbar{background:#1c2128;border-color:#30363d}
html.theme-dark .api:hover{background:#222831}
html.theme-dark .flog,html.theme-dark .badge{color:#b1bac4}
html.theme-dark button{background:#21262d;border-color:#3a4149;color:var(--ink)}
html.theme-dark button:hover{border-color:#5a6470}
html.theme-dark button.primary{background:#4a63d8;border-color:#4a63d8;color:#fff}
html.theme-dark button.danger,html.theme-dark .cfgmsg.warn{background:#331a1a;border-color:#6e3b36;color:#ff8a80}
html.theme-dark button.danger:hover{background:#432222;border-color:#8a4a44}
html.theme-dark .badge.on,html.theme-dark .cfgmsg.ok{background:#12301f;border-color:#2a6e48;color:#5ddb92}
html.theme-dark .badge.off{background:#331a1a;color:#ff8a80}
html.theme-dark .ok{color:#5ddb92}
html.theme-dark .warn{color:#ff8a80}
html.theme-dark .sec{color:#e0b070;background:#2d2418}
html.theme-dark #zformbox .sec{color:#7ee0ac;background:#143026}
html.theme-dark .opts input[type=checkbox],html.theme-dark .ca-editor .ca-folder input[type=checkbox]{border-color:#4a525c;background-color:#0d1117}
html.theme-dark .opts label.off{color:#6e7681}
html.theme-dark .cleanup-row{background:#161b22;border-color:#4a525c}
html.theme-dark .cleanup-row label{color:var(--ink)}
html.theme-dark .theme-row label{color:var(--ink)}
html.theme-dark .theme-icon{background:transparent;border-color:transparent;color:var(--ink)}
html.theme-dark .theme-icon:hover,.theme-icon:active,.theme-icon:focus{background:transparent}
html.theme-dark .m-help{background:#161b22;border-color:#4a525c}
html.theme-dark .m-help>summary{color:var(--ink)}
html.theme-dark .cleanup-row input[type=checkbox]{background:#30363d;border-color:#9aa4b2}
html.theme-dark .cleanup-row input[type=checkbox]::before{background:#9aa4b2}
html.theme-dark .cleanup-row input[type=checkbox]:checked{background:#4a63d8;border-color:#4a63d8}
html.theme-dark .cleanup-row input[type=checkbox]:checked::before{background:#fff}
html.theme-dark .keydot{background:#ff8a80}
html.theme-dark .keydot.on{background:#5ddb92}
html.theme-dark #day_box label span,html.theme-dark #z_day_box label span{color:#b1bac4}
html.theme-dark #tformbox{border-color:#6b533a}
html.theme-dark #zformbox{border-color:#3d6b50}
html.theme-dark .apikeybox{border-color:#6b533a;background:#241c14}
html.theme-dark .tcur{background:#0d1117;border-color:#30363d;color:var(--ink)}
html.theme-dark .tcur::after{border-color:#8b949e}
html.theme-dark .topts{background:#161b22;border-color:#30363d}
html.theme-dark .topt:hover,html.theme-dark .topt.on{background:#1f2a4a;color:var(--brand);border-radius:0}
html.theme-dark #pv{background:rgba(0,0,0,.78)}
html.theme-dark #pv .bar{background:rgba(34,40,49,.30);border-bottom-color:rgba(255,255,255,.10)}
html.theme-dark #pv .card{background:#222831;border:1px solid #3a4149;box-shadow:0 12px 40px rgba(0,0,0,.5)}
html.theme-dark #pv .body{background:#0d1117}
html.theme-dark #pv .foot{background:rgba(34,40,49,.30);border-top-color:rgba(255,255,255,.10)}
html.theme-dark #pv .pvn{background:rgba(20,24,30,.45);color:#fff}
html.theme-dark #pv .pvn:hover{background:rgba(20,24,30,.72)}
html.theme-dark #pv.full{background:#000}
html.theme-dark #pv.full .card{background:#000;border:0;box-shadow:none}
html.theme-dark #pv.full .bar{background:rgba(20,24,30,.30);border-bottom-color:rgba(255,255,255,.14)}
html.theme-dark #pv.full .bar span{color:#fff}
html.theme-dark #pv.full .body{background:#000}
html.theme-dark #pv.full .foot{background:rgba(20,24,30,.30);border-top-color:rgba(255,255,255,.14)}
/* 预览栏按钮：透明底 + 圆角边框（覆盖浅色/深色/危险按钮及其 hover 背景） */
#pv .bar button,#pv .foot button,#pv .bar button:hover,#pv .foot button:hover{background:transparent}
/* 预览栏按钮与标题统一 #282828；删除按钮 #bc0404 */
#pv .bar button,#pv .foot button,#pv .bar button:hover,#pv .foot button:hover{border-color:#282828;color:#282828}
#pv .bar #pvTitle,html.theme-dark #pv.full .bar #pvTitle{color:#282828}
#pv .foot #pvDel,#pv .foot #pvDel:hover{border-color:#bc0404;color:#bc0404}
/* 底栏图标按钮：旋转/全屏，方形紧凑 */
/* 电脑窗口预览：底栏图标圆形边框；底栏自身补下圆角（fnOS WebView 对父级 overflow+圆角裁剪不稳） */
#pv:not(.full) .foot{border-radius:0 0 12px 12px}
#pv:not(.full) .foot button{border-radius:999px}
#pv .foot #pvMagic,#pv .foot #pvDel,#pv .foot #pvMove,#pv .foot #pvInfo,#pv .foot #pvRotCcw,#pv .foot #pvRot,#pv .foot #pvSaveRot,#pv .foot #pvFull{display:inline-flex;align-items:center;justify-content:center;flex:none;padding:0;width:30px;height:30px}
#pv .foot #pvMagic svg,#pv .foot #pvDel svg,#pv .foot #pvMove svg,#pv .foot #pvInfo svg,#pv .foot #pvRotCcw svg,#pv .foot #pvRot svg,#pv .foot #pvSaveRot svg,#pv .foot #pvFull svg{width:16px;height:16px;stroke:currentColor;fill:none;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
/* 旋转按钮：电脑端与手机端底栏都显示（沿用底栏图标按钮规则，此处不再隐藏） */
/* 长图滚动条：隐藏原生滚动条，改用悬浮在图片上的半透明自定义滑块 */
#pv .bwrap{position:relative;flex:1 1 auto;min-height:0;display:flex}
#pv .body{flex:1 1 auto;overflow:auto;scrollbar-width:none;-ms-overflow-style:none}
#pv .body::-webkit-scrollbar{display:none;width:0;height:0}
#pv .pvscroll{position:absolute;top:0;right:1px;bottom:0;width:3px;z-index:3;
pointer-events:none;background:transparent}
#pv .pvscroll i{position:absolute;right:0;width:3px;min-height:24px;border-radius:6px;
background:rgba(0,0,0,.3);-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
/* 全屏预览复用同一套配色与滚动条样式（显式提高优先级覆盖 #pv.full 内部规则） */
#pv.full .bar button,#pv.full .foot button,#pv.full .bar button:hover,#pv.full .foot button:hover{background:transparent;border-color:#282828;color:#282828}
#pv.full .bar #pvTitle,html.theme-dark #pv.full .bar #pvTitle{color:#282828}
#pv.full .foot #pvDel,#pv.full .foot #pvDel:hover{border-color:#bc0404;color:#bc0404}
#pv.full .pvscroll{right:1px}
#pv.full .pvscroll i{width:3px;background:rgba(0,0,0,.3)}
/* 电脑端全屏：复用手机旋转预览的胶囊顶栏/底栏（居中悬浮、两栏同宽，JS 同步宽度） */
@media(min-width:901px){
 #pv.full .bar,#pv.full .foot{left:50%;right:auto;transform:translateX(-50%);
  width:max-content;max-width:none;height:48px;flex-wrap:nowrap;
  padding:0 12px;border:0;border-radius:999px}
 #pv.full .bar{top:12px}
 #pv.full .foot{bottom:12px}
 #pv.full .foot button{border-radius:999px}
 #pv.full .bar button{width:34px;height:34px;border-radius:50%}
 /* 电脑全屏双击图片：沉浸模式，隐藏所有悬浮元素；再次双击恢复 */
 #pv.full.quiet .bar,#pv.full.quiet .foot,#pv.full.quiet .pvn,#pv.full.quiet .pvscroll,
 #pv.full.quiet .bwrap #pvTitle,#pv.full.quiet .bwrap #pvId,#pv.full.quiet .bwrap #pvIdx,
 #pv.full.quiet .bwrap #pvX{display:none!important}
 /* 电脑窗口预览：中间段单击只隐藏角标/左右按钮/滚动条，保留底栏 */
 #pv:not(.full).quiet .bwrap #pvTitle,#pv:not(.full).quiet .bwrap #pvId,
 #pv:not(.full).quiet .bwrap #pvIdx,#pv:not(.full).quiet .bwrap #pvX,
 #pv:not(.full).quiet .pvn,#pv:not(.full).quiet .pvscroll{display:none!important}
 /* 窗口预览：顶栏/底栏回到 flex 流，与图片顶边/底边对齐，不再覆盖图片 */
 #pv:not(.full) .bar,#pv:not(.full) .foot{position:relative;inset:auto}
}
@media(max-width:900px){
 /* 手机端底栏图标间距比电脑端小 10px；竖屏图标圆形边框 */
 #pv .foot{gap:18px}
 #pv.full .foot button{border-radius:999px}
 /* 手机端直接全屏，无需全屏/退出全屏按钮 */
 #pv .foot #pvFull{display:none}
 /* 图片信息按钮仅在电脑端显示 */
 #pv .foot #pvInfo{display:none}
 /* 手机端显示旋转按钮：逆时针在左、顺时针在右（覆盖底栏隐藏规则） */
 #pv .foot #pvRotCcw,#pv .foot #pvRot{display:inline-flex}
 /* 手机端显示左右切图按钮，贴合图片两侧（JS 计算坐标） */
 #pv.full .pvn{display:inline-flex;width:30px;height:30px}
 #pv.full .pvn svg{width:16px;height:16px}
}
/* 深色模式：预览栏元素改亮色，避免与深色背景融为一体 */
html.theme-dark #pv .bar button,html.theme-dark #pv .foot button,
html.theme-dark #pv .bar button:hover,html.theme-dark #pv .foot button:hover,
html.theme-dark #pv.full .bar button,html.theme-dark #pv.full .foot button,
html.theme-dark #pv.full .bar button:hover,html.theme-dark #pv.full .foot button:hover{
 background:transparent;border-color:#fff;color:#fff}
html.theme-dark #pv .bar #pvTitle,html.theme-dark #pv.full .bar #pvTitle{color:#fff}
html.theme-dark #pv .foot #pvDel,html.theme-dark #pv .foot #pvDel:hover,
html.theme-dark #pv.full .foot #pvDel,html.theme-dark #pv.full .foot #pvDel:hover{border-color:#ff6b6b;color:#ff6b6b}
/* 旋转横屏：卡片按横屏尺寸布局后整张转 90°，顶栏/图片/底栏一起转且铺满视口 */
@media(max-width:900px){
 #pv.rot90 .card,#pv.rot270 .card{position:absolute;left:50%;top:50%;flex:none;
  width:100vh;height:100vw;max-width:none;max-height:none}
 #pv.rot90 .card{transform:translate(-50%,-50%) rotate(90deg)}
 #pv.rot270 .card{transform:translate(-50%,-50%) rotate(-90deg)}
 /* 信息卡片浮层跟随卡片一起旋转：与 .card 同尺寸同变换，卡片贴在旋转后的图片底边 */
 #pv.rot90 #pvInfoBox,#pv.rot270 #pvInfoBox{position:absolute;left:50%;top:50%;right:auto;bottom:auto;
  width:100vh;height:100vw;max-width:none;max-height:none;flex:none}
 #pv.rot90 #pvInfoBox,#pv.rot90 #pvBadBox{transform:translate(-50%,-50%) rotate(90deg)}
 #pv.rot270 #pvInfoBox,#pv.rot270 #pvBadBox{transform:translate(-50%,-50%) rotate(-90deg)}
 /* 坏图提示浮层跟随卡片一起旋转 */
 #pv.rot90 #pvBadBox,#pv.rot270 #pvBadBox{position:absolute;left:50%;top:50%;right:auto;bottom:auto;
  width:100vh;height:100vw;max-width:none;max-height:none;flex:none}
 #pv.rot180 .card{transform:rotate(180deg)}
 /* 旋转后顶栏/底栏：宽度以底栏四按钮为准、两栏同宽（JS 同步），胶囊悬浮在图片上层 */
 #pv.rot90 .bar,#pv.rot270 .bar,
 #pv.rot90 .foot,#pv.rot270 .foot{left:50%;right:auto;transform:translateX(-50%);
  width:max-content;height:48px;max-width:none;flex-wrap:nowrap;
  padding:0 12px;border:0;border-radius:999px}
 #pv.rot90 .bar,#pv.rot270 .bar{top:12px}
 #pv.rot90 .foot,#pv.rot270 .foot{bottom:12px}
 /* 旋转后底栏四按钮胶囊边框、顶栏两图标圆形边框 */
 #pv.rot90 .foot button,#pv.rot270 .foot button{border-radius:999px}
 #pv.rot90 .bar button,#pv.rot270 .bar button{width:34px;height:34px;border-radius:50%}
 /* 两栏悬浮覆盖在图片上层：旋转后内容区铺满整张卡片 */
 #pv.rot90 .body,#pv.rot270 .body{top:0;bottom:0}
 /* 图片铺满窗口，按横屏视口等比缩放不裁切 */
 #pv.rot90 .frame,#pv.rot270 .frame{width:100%;height:100%}
 #pv.rot90 #pvImg,#pv.rot270 #pvImg{width:100%;height:100%;max-width:none;max-height:none;
  margin-left:0;object-fit:contain}
 /* 手机端双击图片：竖屏隐藏角标/左右按钮/滚动条但保留底栏；旋转态(90/270)连底栏一起隐藏 */
 #pv.quiet .bwrap #pvTitle,#pv.quiet .bwrap #pvId,#pv.quiet .bwrap #pvIdx,
 #pv.quiet .bwrap #pvX,#pv.quiet .pvn,#pv.quiet .pvscroll{display:none!important}
 #pv.rot90.quiet .foot,#pv.rot270.quiet .foot{display:none!important}
 /* 手机端：移除底栏标签选中/悬停/点击时的圆角矩形背景，只保留文字和图标高亮 */
 .nav a,.nav a.on,.nav a:hover,.nav a:active,
 html.theme-dark .nav a.on,html.theme-dark .nav a:hover,html.theme-dark .nav a:active{background:transparent}
 /* 去掉 WebView 点击链接时默认的灰色圆角高亮块 */
 .nav a{-webkit-tap-highlight-color:transparent}
}
/* 全局悬浮魔术师按钮：所有面板可用；预览打开时隐藏（预览内已有魔术师按钮） */
/* 电脑端魔术师按钮：侧栏标签栏下方，圆角矩形整行 */
#magicFab{width:100%;flex:none;margin-top:0;padding:10px 12px 10px 23px;border:0;border-radius:9px;
 background:var(--brand);color:#fff;display:flex;align-items:center;gap:10px;
 font-size:14px;cursor:pointer;text-align:left;
 box-shadow:0 2px 8px rgba(74,99,216,.22);-webkit-tap-highlight-color:transparent}
#magicFab svg{width:17px;height:17px;flex:none;fill:none;stroke:currentColor;stroke-width:1.8;stroke-linecap:round;stroke-linejoin:round}
#magicFab:hover{background:#3f56c6}
#magicFab:disabled{opacity:.6;cursor:default}
body.pv-open #magicFab{display:none}
#mfCfm{position:fixed;inset:0;z-index:10000;display:none;align-items:center;
 justify-content:center;padding:18px;background:rgba(20,24,30,.55)}
#mfCfm .cfmcard{background:#fff;border-radius:12px;width:100%;max-width:340px;
 padding:18px 18px 16px;box-shadow:0 10px 30px rgba(0,0,0,.25)}
#mfCfm .cfmt{font-size:15px;font-weight:650;color:#1f2328;margin-bottom:8px}
#mfCfm .cfmd{font-size:13px;line-height:1.6;color:#4a5361;overflow-wrap:anywhere;white-space:pre-line}
#mfCfm .cfmact{display:flex;justify-content:flex-end;gap:8px;margin-top:16px}
#mfCfm .cfmt{text-align:center}
#mfCfm.risk .cfmact{justify-content:space-between}
#mfCfm .cfmact button{padding:7px 14px;border-radius:8px;border:1px solid var(--line);
 background:#fff;color:var(--ink);font-size:13px;cursor:pointer}
#mfCfm .cfmact button.danger{background:#d92d20;border-color:#d92d20;color:#fff}
#mfCfm.risk #mfNo{background:#f0f2f5;border-color:#d0d5dd}
html.theme-dark #mfCfm .cfmcard{background:#161b22}
html.theme-dark #mfCfm .cfmt{color:var(--ink)}
html.theme-dark #mfCfm .cfmd{color:var(--muted)}
html.theme-dark #mfCfm .cfmact button{background:#21262d;border-color:#30363d;color:var(--ink)}
html.theme-dark #mfCfm .cfmact button.danger{background:#d92d20;border-color:#d92d20;color:#fff}
html.theme-dark #mfCfm.risk #mfNo{background:#30363d;border-color:#444c56}
@media(max-width:900px){
 #magicFab{position:fixed;right:14px;bottom:calc(70px + env(safe-area-inset-bottom,0px));z-index:150;
  width:46px;height:46px;margin:0;padding:0;border-radius:50%;justify-content:center;
  box-shadow:0 4px 16px rgba(31,35,40,.22)}
 #magicFab svg{width:24px;height:24px}
 #magicFab .mfab-t{display:none}
 /* 手机端输入框聚焦：去掉默认蓝色粗焦点环，改主题色 1px 边框 */
 html input:focus,html select:focus,html textarea:focus{outline:none;box-shadow:none;border:1px solid var(--brand)}
}
</style></head><body><div class="layout">
<div class="leftcol">
<aside class="side">
<div class="brand"><img src="$base/_brand" alt=""><b>$title · 燃图</b></div>
<nav class="nav" id="nav">
<a data-p="run" class="on" title="概览"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="M3.75 6A2.25 2.25 0 0 1 6 3.75h2.25A2.25 2.25 0 0 1 10.5 6v2.25a2.25 2.25 0 0 1-2.25 2.25H6a2.25 2.25 0 0 1-2.25-2.25V6ZM3.75 15.75A2.25 2.25 0 0 1 6 13.5h2.25a2.25 2.25 0 0 1 2.25 2.25V18a2.25 2.25 0 0 1-2.25 2.25H6A2.25 2.25 0 0 1 3.75 18v-2.25ZM13.5 6a2.25 2.25 0 0 1 2.25-2.25H18A2.25 2.25 0 0 1 20.25 6v2.25A2.25 2.25 0 0 1 18 10.5h-2.25a2.25 2.25 0 0 1-2.25-2.25V6ZM13.5 15.75a2.25 2.25 0 0 1 2.25-2.25H18a2.25 2.25 0 0 1 2.25 2.25V18A2.25 2.25 0 0 1 18 20.25h-2.25A2.25 2.25 0 0 1 13.5 18v-2.25Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path fill-rule="evenodd" d="M3 6a3 3 0 0 1 3-3h2.25a3 3 0 0 1 3 3v2.25a3 3 0 0 1-3 3H6a3 3 0 0 1-3-3V6Zm9.75 0a3 3 0 0 1 3-3H18a3 3 0 0 1 3 3v2.25a3 3 0 0 1-3 3h-2.25a3 3 0 0 1-3-3V6ZM3 15.75a3 3 0 0 1 3-3h2.25a3 3 0 0 1 3 3V18a3 3 0 0 1-3 3H6a3 3 0 0 1-3-3v-2.25Zm9.75 0a3 3 0 0 1 3-3H18a3 3 0 0 1 3 3V18a3 3 0 0 1-3 3h-2.25a3 3 0 0 1-3-3v-2.25Z" clip-rule="evenodd"/></svg>概览</a>
<a data-p="api" title="接口列表"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="M3.75 12h16.5m-16.5 3.75h16.5M3.75 19.5h16.5M5.625 4.5h12.75a1.875 1.875 0 0 1 0 3.75H5.625a1.875 1.875 0 0 1 0-3.75Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path d="M5.625 3.75a2.625 2.625 0 1 0 0 5.25h12.75a2.625 2.625 0 0 0 0-5.25H5.625ZM3.75 11.25a.75.75 0 0 0 0 1.5h16.5a.75.75 0 0 0 0-1.5H3.75ZM3 15.75a.75.75 0 0 1 .75-.75h16.5a.75.75 0 0 1 0 1.5H3.75a.75.75 0 0 1-.75-.75ZM3.75 18.75a.75.75 0 0 0 0 1.5h16.5a.75.75 0 0 0 0-1.5H3.75Z"/></svg>接口列表</a>
<a data-p="wall" title="壁纸采集"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="m2.25 15.75 5.159-5.159a2.25 2.25 0 0 1 3.182 0l5.159 5.159m-1.5-1.5 1.409-1.409a2.25 2.25 0 0 1 3.182 0l2.909 2.909m-18 3.75h16.5a1.5 1.5 0 0 0 1.5-1.5V6a1.5 1.5 0 0 0-1.5-1.5H3.75A1.5 1.5 0 0 0 2.25 6v12a1.5 1.5 0 0 0 1.5 1.5Zm10.5-11.25h.008v.008h-.008V8.25Zm.375 0a.375.375 0 1 1-.75 0 .375.375 0 0 1 .75 0Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path fill-rule="evenodd" d="M1.5 6a2.25 2.25 0 0 1 2.25-2.25h16.5A2.25 2.25 0 0 1 22.5 6v12a2.25 2.25 0 0 1-2.25 2.25H3.75A2.25 2.25 0 0 1 1.5 18V6ZM3 16.06V18c0 .414.336.75.75.75h16.5A.75.75 0 0 0 21 18v-1.94l-2.69-2.689a1.5 1.5 0 0 0-2.12 0l-.88.879.97.97a.75.75 0 1 1-1.06 1.06l-5.16-5.159a1.5 1.5 0 0 0-2.12 0L3 16.061Zm10.125-7.81a1.125 1.125 0 1 1 2.25 0 1.125 1.125 0 0 1-2.25 0Z" clip-rule="evenodd"/></svg>壁纸采集</a>
<a data-p="zip" title="图片压缩"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="m20.25 7.5-.625 10.632a2.25 2.25 0 0 1-2.247 2.118H6.622a2.25 2.25 0 0 1-2.247-2.118L3.75 7.5m8.25 3v6.75m0 0-3-3m3 3 3-3M3.375 7.5h17.25c.621 0 1.125-.504 1.125-1.125v-1.5c0-.621-.504-1.125-1.125-1.125H3.375c-.621 0-1.125.504-1.125 1.125v1.5c0 .621.504 1.125 1.125 1.125Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path d="M3.375 3C2.339 3 1.5 3.84 1.5 4.875v.75c0 1.036.84 1.875 1.875 1.875h17.25c1.035 0 1.875-.84 1.875-1.875v-.75C22.5 3.839 21.66 3 20.625 3H3.375Z"/><path fill-rule="evenodd" d="m3.087 9 .54 9.176A3 3 0 0 0 6.62 21h10.757a3 3 0 0 0 2.995-2.824L20.913 9H3.087ZM12 10.5a.75.75 0 0 1 .75.75v4.94l1.72-1.72a.75.75 0 1 1 1.06 1.06l-3 3a.75.75 0 0 1-1.06 0l-3-3a.75.75 0 1 1 1.06-1.06l1.72 1.72v-4.94a.75.75 0 0 1 .75-.75Z" clip-rule="evenodd"/></svg>图片压缩</a>
<a data-p="set" title="设置"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="M9.594 3.94c.09-.542.56-.94 1.11-.94h2.593c.55 0 1.02.398 1.11.94l.213 1.281c.063.374.313.686.645.87.074.04.147.083.22.127.325.196.72.257 1.075.124l1.217-.456a1.125 1.125 0 0 1 1.37.49l1.296 2.247a1.125 1.125 0 0 1-.26 1.431l-1.003.827c-.293.241-.438.613-.43.992a7.723 7.723 0 0 1 0 .255c-.008.378.137.75.43.991l1.004.827c.424.35.534.955.26 1.43l-1.298 2.247a1.125 1.125 0 0 1-1.369.491l-1.217-.456c-.355-.133-.75-.072-1.076.124a6.47 6.47 0 0 1-.22.128c-.331.183-.581.495-.644.869l-.213 1.281c-.09.543-.56.94-1.11.94h-2.594c-.55 0-1.019-.398-1.11-.94l-.213-1.281c-.062-.374-.312-.686-.644-.87a6.52 6.52 0 0 1-.22-.127c-.325-.196-.72-.257-1.076-.124l-1.217.456a1.125 1.125 0 0 1-1.369-.49l-1.297-2.247a1.125 1.125 0 0 1 .26-1.431l1.004-.827c.292-.24.437-.613.43-.991a6.932 6.932 0 0 1 0-.255c.007-.38-.138-.751-.43-.992l-1.004-.827a1.125 1.125 0 0 1-.26-1.43l1.297-2.247a1.125 1.125 0 0 1 1.37-.491l1.216.456c.356.133.751.072 1.076-.124.072-.044.146-.086.22-.128.332-.183.582-.495.644-.869l.214-1.28Z"/><path stroke-linecap="round" stroke-linejoin="round" d="M15 12a3 3 0 1 1-6 0 3 3 0 0 1 6 0Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path fill-rule="evenodd" d="M11.078 2.25c-.917 0-1.699.663-1.85 1.567L9.05 4.889c-.02.12-.115.26-.297.348a7.493 7.493 0 0 0-.986.57c-.166.115-.334.126-.45.083L6.3 5.508a1.875 1.875 0 0 0-2.282.819l-.922 1.597a1.875 1.875 0 0 0 .432 2.385l.84.692c.095.078.17.229.154.43a7.598 7.598 0 0 0 0 1.139c.015.2-.059.352-.153.43l-.841.692a1.875 1.875 0 0 0-.432 2.385l.922 1.597a1.875 1.875 0 0 0 2.282.818l1.019-.382c.115-.043.283-.031.45.082.312.214.641.405.985.57.182.088.277.228.297.35l.178 1.071c.151.904.933 1.567 1.85 1.567h1.844c.916 0 1.699-.663 1.85-1.567l.178-1.072c.02-.12.114-.26.297-.349.344-.165.673-.356.985-.57.167-.114.335-.125.45-.082l1.02.382a1.875 1.875 0 0 0 2.28-.819l.923-1.597a1.875 1.875 0 0 0-.432-2.385l-.84-.692c-.095-.078-.17-.229-.154-.43a7.614 7.614 0 0 0 0-1.139c-.016-.2.059-.352.153-.43l.84-.692c.708-.582.891-1.59.433-2.385l-.922-1.597a1.875 1.875 0 0 0-2.282-.818l-1.02.382c-.114.043-.282.031-.449-.083a7.49 7.49 0 0 0-.985-.57c-.183-.087-.277-.227-.297-.348l-.179-1.072a1.875 1.875 0 0 0-1.85-1.567h-1.843ZM12 15.75a3.75 3.75 0 1 0 0-7.5 3.75 3.75 0 0 0 0 7.5Z" clip-rule="evenodd"/></svg>设置</a>
<a data-p="help" title="使用说明"><svg viewBox="0 0 24 24" style="stroke-width:1.5"><path stroke-linecap="round" stroke-linejoin="round" d="M9.879 7.519c1.171-1.025 3.071-1.025 4.242 0 1.172 1.025 1.172 2.687 0 3.712-.203.179-.43.326-.67.442-.745.361-1.45.999-1.45 1.827v.75M21 12a9 9 0 1 1-18 0 9 9 0 0 1 18 0Zm-9 5.25h.008v.008H12v-.008Z"/></svg><svg class="ico-f" viewBox="0 0 24 24"><path fill-rule="evenodd" d="M2.25 12c0-5.385 4.365-9.75 9.75-9.75s9.75 4.365 9.75 9.75-4.365 9.75-9.75 9.75S2.25 17.385 2.25 12Zm11.378-3.917c-.89-.777-2.366-.777-3.255 0a.75.75 0 0 1-.988-1.129c1.454-1.272 3.776-1.272 5.23 0 1.513 1.324 1.513 3.518 0 4.842a3.75 3.75 0 0 1-.837.552c-.676.328-1.028.774-1.028 1.152v.75a.75.75 0 0 1-1.5 0v-.75c0-1.279 1.06-2.107 1.875-2.502.182-.088.351-.199.503-.331.83-.727.83-1.857 0-2.584ZM12 18a.75.75 0 1 0 0-1.5.75.75 0 0 0 0 1.5Z" clip-rule="evenodd"/></svg>使用说明</a>
</nav>
</aside>
<button id="magicFab" type="button" title="魔术师"></button>
</div>
<main class="main">
<section class="panel on" id="panel-run">
<div class="card c-run"><h2>运行状态</h2><div class="card-body"><div class="stats">
<div class="stat"><div class="k">图片根目录</div><div class="v"><code>$root</code></div></div>
<div class="stat"><div class="k">接口 / 图片</div><div class="v">$apicount 个接口 · $imgcount 张图片</div></div>
<div class="stat"><div class="k">网关入口</div><div class="v $gwclass">$gwstate</div></div>
<div class="stat"><div class="k">Wallhaven API Key</div><div class="v" id="ovKey">—</div></div>
<div class="stat"><div class="k">目录状态</div><div class="v $stateclass">$state</div></div>
<div class="stat"><div class="k">一致性体检</div><div class="v" id="ovCheck">—</div></div>
<div class="stat"><div class="k">壁纸采集任务</div><div class="v" id="ovFetch">—</div></div>
<div class="stat"><div class="k">图片压缩任务</div><div class="v" id="ovZip">—</div></div>
<div class="stat"><div class="k">服务端口</div><div class="v">$port</div></div>
<div class="stat"><div class="k">版本号</div><div class="v">v$version</div></div>
</div></div></div>
</section>

<section class="panel" id="panel-api">
<div class="card c-api"><h2>接口列表</h2><div class="card-body">
<details class="autoapis" open><summary><span class="autoapis-title">多文件夹聚合接口(<b>$customcount</b>)</span><button type="button" class="primary ca-new" id="caNew" title="新建聚合接口" aria-label="新建聚合接口"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M12 4.5v15m7.5-7.5h-15"/></svg></button></summary><div class="apis">
<div class="ca-editor" id="caEditor" style="display:none">
<div class="ca-row">
<div class="ca-field"><label for="caName">接口名称（建议英文）</label>
<input id="caName" type="text" maxlength="128" placeholder="例如：Dailyup"></div>
<div class="ca-field"><label for="caTags">标签（选填）</label>
<input id="caTags" type="text" maxlength="128" placeholder="例如：风景、人物"></div>
<div class="ca-field"><label for="caPush">推送频率</label>
<input id="caPush" type="text" maxlength="16" placeholder="00:00:00"></div>
</div>
<div class="kv">选择要聚合的文件夹（最少选择2个）</div>
<div class="ca-folders" id="caFolders"></div>
<div class="btnrow"><button id="caCancel"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18 18 6M6 6l12 12"/></svg>取消</button><button class="primary" id="caSave"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存</button></div>
<div id="caMsg" class="cfgmsg"></div>
</div>
$rows</div></details>
<details class="autoapis"><summary><span class="autoapis-title">单文件夹接口(<b>$autocount</b>)</span><span class="kv">按图片文件夹自动生成</span></summary><div class="apis">
<div class="ca-editor ae-editor" id="aeEditor" style="display:none">
<div class="ca-row">
<div class="ca-field"><label for="aeName">接口</label><input id="aeName" type="text" readonly></div>
<div class="ca-field"><label for="aePush">推送频率</label><input id="aePush" type="text" maxlength="16" placeholder="00:00:00"></div>
</div>
<div class="kv">格式 时:分:秒，00:00:00 表示不限制；间隔内的请求回放上一张图。</div>
<div class="btnrow"><button id="aeCancel"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M6 18 18 6M6 6l12 12"/></svg>取消</button><button class="primary" id="aeSave"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存</button></div>
<div id="aeMsg" class="cfgmsg"></div>
</div>
$autoRows</div></details></div></div>
</section>

<section class="panel" id="panel-set">
<div class="card c-set"><h2>设置<button id="themeIcon" class="theme-icon" type="button" title="主题：跟随系统（点击切换）"><svg viewBox="0 0 24 24"><path d="M12 8a2.83 2.83 0 0 0 4 4 4 4 0 1 1-4-4"/><path d="M12 2v2"/><path d="M12 20v2"/><path d="m4.9 4.9 1.4 1.4"/><path d="m17.7 17.7 1.4 1.4"/><path d="M2 12h2"/><path d="M20 12h2"/><path d="m6.3 17.7-1.4 1.4"/><path d="m19.1 4.9-1.4 1.4"/></svg></button></h2><div class="card-body">
<div class="grid theme-grid">
<div class="sm"><label for="f_port">服务端口</label><input id="f_port" type="number" min="1024" max="65535" value="$port"></div>
<div class="grow"><label for="f_root">图片根目录（留空=自动使用已授权目录）</label>
<input id="f_root" type="text" value="$root_value" placeholder="留空即自动跟随应用权限中授权的文件夹"></div>
<div class="sm"><label for="f_ttl">缓存秒数</label><input id="f_ttl" type="number" min="1" max="3600" value="$ttl"></div>
<div class="btnrow" style="display:flex;align-items:center;gap:8px;flex:1 1 330px;min-width:0"><button class="primary" id="save"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存并应用</button>
<button id="reload"><svg viewBox="0 0 24 24" aria-hidden="true"><polyline points="23 4 23 10 17 10"/><polyline points="1 20 1 14 7 14"/><path d="M3.51 9a9 9 0 0 1 14.85-3.36L23 10M1 14l4.64 4.36A9 9 0 0 0 20.49 15"/></svg>立即刷新</button>
<button id="consistency" title="只读检查索引、删除、拉黑三者是否有偏差，不修改任何文件"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M11 2v2M5 2v2m0-1H4a2 2 0 0 0-2 2v4a6 6 0 0 0 12 0V5a2 2 0 0 0-2-2h-1"/><path d="M8 15a6 6 0 0 0 12 0v-3"/><circle cx="20" cy="10" r="2"/></svg>一致性体检<span id="chkicon" class="chkicon" title="点击查看体检详情" role="button" tabindex="0"></span></button></div>
</div>
<div id="checkmsg" class="cfgmsg"></div>
<div id="cfgmsg" class="cfgmsg"></div>
<div id="msg"></div>
<div class="cleanup-row" style="margin-top:14px"><label>清理自传图副本<input type="checkbox" id="f_cleanup_uploads"$cupchecked></label>
<span class="kv">开启后，删除自传图或点魔术师时会按内容指纹同步清理其他目录里的相同图片（关闭时只清理采集图）</span></div>
<div class="cleanup-row" style="margin-top:10px"><label>深度坏图扫描<input type="checkbox" id="f_deep_scan"$deepchecked></label>
<span class="kv">关闭时魔术师和一致性体检只按图片尾标记扫描损坏图(快)；开启后会逐张解码检测图片，图片多或主机配置低时可能耗时很久甚至宕机。</span></div>
<details class="m-help" id="mhelp"><summary>使用说明</summary><div class="help-body" id="mhelpbody"></div></details>
</div></div>
</section>

<section class="panel" id="panel-wall">
<div class="card c-wall"><h2>Wallhaven壁纸采集</h2><div class="card-body">
<div class="apikeybox">
<label for="api_key">Wallhaven API Key<span class="keydot" id="keystate" title="检测中…"></span></label>
<div class="frow"><input id="api_key" type="password" placeholder="留空并保存=清除 Key，仅可下载SFW">
<button class="primary" id="keysave"><svg viewBox="0 0 24 24"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存</button></div>
</div>
<div id="tasklist"></div>
<div class="frow"><button class="primary" id="tnew"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M12 4.5v15m7.5-7.5h-15"/></svg>新建任务</button></div>
<details id="tformbox" style="margin-top:14px"><summary style="cursor:pointer;font-size:13px;color:#656d76">任务参数与筛选条件</summary>
<div class="grid eqrow">
<div><label for="t_name">任务名称</label><input id="t_name" type="text" placeholder="例如 每日动漫壁纸"></div>
<div><label for="t_target">目标分类（子文件夹名）</label><input id="t_target" type="text" value="Wallhaven"></div>
<div><label for="t_count">每次下载张数（最多 480）</label><input id="t_count" type="number" min="1" max="480" value="24" oninput="if(this.value!==''&&+this.value>480)this.value=480"></div>
<div><label for="t_enabled">状态</label><select id="t_enabled"><option value="1">启用</option><option value="0">停用</option></select></div>
</div>
<div class="sec">循环模式</div>
<div class="sched">
<div class="sf clr"><label>开始前清空目标分类文件夹</label>
<div class="opts clrbox"><label><input type="checkbox" id="t_clear"><span>清空后再采集</span></label></div></div>
<div class="sf tm"><label for="t_time">执行时刻（HH:MM）</label><input id="t_time" type="text" value="03:00" placeholder="03:00"></div>
<div class="sf week">
<label>每周（全不选=单次）</label>
<div class="opts" id="day_box">
<label><input type="checkbox" id="day1" value="1"><span>一</span></label>
<label><input type="checkbox" id="day2" value="2"><span>二</span></label>
<label><input type="checkbox" id="day3" value="3"><span>三</span></label>
<label><input type="checkbox" id="day4" value="4"><span>四</span></label>
<label><input type="checkbox" id="day5" value="5"><span>五</span></label>
<label><input type="checkbox" id="day6" value="6"><span>六</span></label>
<label><input type="checkbox" id="day7" value="7"><span>日</span></label>
</div>
</div>
</div>
<div class="filterrow" style="margin-top:14px">
<div>
<div class="sec">壁纸类型</div>
<div class="opts" id="cat_box">
<label><input type="checkbox" id="cat0">通用</label>
<label><input type="checkbox" id="cat1">动漫</label>
<label><input type="checkbox" id="cat2">人物</label>
</div>
</div>
<div>
<div class="sec">纯净度</div>
<div class="opts" id="pur_box">
<label><input type="checkbox" id="pur0">SFW</label>
<label id="pur1_l"><input type="checkbox" id="pur1">Sketchy</label>
<label id="pur2_l"><input type="checkbox" id="pur2">NSFW</label>
</div>
</div>
</div>
<div class="filterrow" style="margin-top:14px">
<div>
<div class="sec">比例（全不选=不限）</div>
<div class="opts" id="ratio_box">
<label><input type="checkbox" value="landscape">横屏</label>
<label><input type="checkbox" value="portrait">竖屏</label>
<label><input type="checkbox" value="1x1">正方形</label>
</div>
</div>
<div>
<div class="sec">排序（单选）</div>
<div class="opts" id="sort_box">
<label><input type="checkbox" value="hot">热门</label>
<label><input type="checkbox" value="toplist">最近一周</label>
<label><input type="checkbox" value="favorites">收藏量</label>
<label><input type="checkbox" value="views">浏览量</label>
</div>
</div>
</div>
<div class="sec">高级筛选</div>
<div class="grid advrow">
<div class="eq"><label for="t_start">起始页码<span class="hint">0=随机起点</span></label><input id="t_start" type="number" min="0" max="500" value="0"></div>
<div class="eq"><label for="t_end">结束页码<span class="hint">0=不限 · 单次最多翻100页</span></label><input id="t_end" type="number" min="0" max="500" value="0"></div>
<div class="eq"><label for="t_short">尺寸限制<span class="hint">短边≥px，0=不限</span></label><input id="t_short" type="number" min="0" max="10000" value="0"></div>
<div class="eq"><label for="t_minfav">最小收藏数<span class="hint">0=不限</span></label><input id="t_minfav" type="number" min="0" value="0"></div>
<div class="eq"><label for="t_minsize">最小体积 KB<span class="hint">0=不限</span></label><input id="t_minsize" type="number" min="0" value="0"></div>
<div class="eq"><label for="t_maxsize">最大体积 MB<span class="hint">0=不限</span></label><input id="t_maxsize" type="number" min="0" value="0"></div>
</div>
<div class="frow"><button class="primary" id="tsave"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存任务</button><button id="tcancel"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18 18 6M6 6l12 12"/></svg>取消</button></div>
<p class="meta" id="tformmsg"></p>
</details>
<div class="cfgmsg" id="tmsg"></div>
<div class="flog" id="tlog" style="display:none"></div>
</div></div>
</section>

<section class="panel" id="panel-zip">
<div class="card c-zip"><h2>图片压缩</h2><div class="card-body">
<div id="zlist"></div>
<div class="frow"><button class="primary" id="znew"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M12 4.5v15m7.5-7.5h-15"/></svg>新建压缩任务</button></div>
<details id="zformbox" style="margin-top:14px"><summary style="cursor:pointer;font-size:13px;color:#656d76">压缩任务参数</summary>
<div class="grid eqrow">
<div><label for="z_name">任务名称</label><input id="z_name" type="text" placeholder="例如 每日压缩壁纸"></div>
<div class="zpath"><label for="z_src">源目录</label><input id="z_src" type="text" value="/vol2/1000/Media/Wallhaven" placeholder="绝对路径"></div>
<div class="zpath"><label for="z_backup">备份目录<span class="hint">留空则不备份</span></label><input id="z_backup" type="text" value="/vol2/1000/Media/Image/Wall-Backup" placeholder="留空则不备份"></div>
<div><label for="z_enabled">状态</label><select id="z_enabled"><option value="1">启用</option><option value="0">停用</option></select></div>
</div>
<div class="sec">压缩规则</div>
<div class="grid advrow">
<div class="eq"><label for="z_height">短边最大PX<span class="hint">0=不限，宽高较小一边</span></label><input id="z_height" type="number" min="0" max="20000" value="2160"></div>
<div class="eq"><label for="z_size">最大体积 MB<span class="hint">0=不限</span></label><input id="z_size" type="number" min="0" max="2000" value="5"></div>
<div class="eq"><label for="z_qmax">质量上限<span class="hint">98=高保真</span></label><input id="z_qmax" type="number" min="1" max="100" value="98"></div>
<div class="eq"><label for="z_qmin">质量下限<span class="hint">底线</span></label><input id="z_qmin" type="number" min="1" max="100" value="85"></div>
</div>
<div class="opts" style="margin-top:12px">
<label><input type="checkbox" id="z_tojpg" checked>统一转JPG</label>
<label><input type="checkbox" id="z_rec">包含子目录</label>
<label><input type="checkbox" id="z_fullbackup" onchange="if(this.checked)document.getElementById('z_dedupbackup').checked=false">全量备份</label>
<label><input type="checkbox" id="z_dedupbackup" onchange="if(this.checked)document.getElementById('z_fullbackup').checked=false">去重备份</label>
</div>
<div class="sec">循环模式</div>
<div class="sched">
<div class="sf tm"><label for="z_time">执行时刻（HH:MM）</label><input id="z_time" type="text" value="03:00" placeholder="03:00"></div>
<div class="sf week">
<label>每周（全不选=单次）</label>
<div class="opts" id="z_day_box">
<label><input type="checkbox" id="zday1" value="1"><span>一</span></label>
<label><input type="checkbox" id="zday2" value="2"><span>二</span></label>
<label><input type="checkbox" id="zday3" value="3"><span>三</span></label>
<label><input type="checkbox" id="zday4" value="4"><span>四</span></label>
<label><input type="checkbox" id="zday5" value="5"><span>五</span></label>
<label><input type="checkbox" id="zday6" value="6"><span>六</span></label>
<label><input type="checkbox" id="zday7" value="7"><span>日</span></label>
</div>
</div>
</div>
<div class="frow"><button class="primary" id="zsave"><svg viewBox="0 0 24 24" aria-hidden="true"><path d="M19 21H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h11l5 5v11a2 2 0 0 1-2 2z"/><polyline points="17 21 17 13 7 13 7 21"/><polyline points="7 3 7 8 15 8"/></svg>保存任务</button><button id="zcancel"><svg viewBox="0 0 24 24" aria-hidden="true"><path stroke-linecap="round" stroke-linejoin="round" d="M6 18 18 6M6 6l12 12"/></svg>取消</button></div>
<p class="meta" id="zformmsg"></p>
</details>
<div class="cfgmsg" id="zmsg"></div>
<div class="flog" id="zlog" style="display:none"></div>
</div></div>
</section>

<section class="panel" id="panel-help">
<div class="card c-help"><div id="helpbox"><div class="help-summary">使用说明</div><div class="help-body">
<p class="meta"><b>新增接口</b>：图库里新建子文件夹并放入图片，最多等 $ttl 秒自动生效；结构为 <code>分类名/*.jpg</code>，接口名不区分大小写。</p>
<p class="meta"><b>缓存</b>：只缓存目录扫描结果 $ttl 秒，不缓存图片；采集、压缩、删图会自动更新，外部改动后点「立即刷新」即时生效。</p>
<p class="meta"><b>随机图 API</b>：给出随机接口，跟随当前域名/IP，端口固定为 $port，可直接外链；网关地址 <code>$gwurl</code> 仅登录态可用。</p>
<p class="meta"><b>顺序图 API</b>：按下载顺序轮流返回图片，每次请求自动返回下一张、不重复，适合电视/轮播自动换图；每点一次复制会生成一个专属地址，不同设备各用一个地址、计数互不干扰，进度保存在服务端；地址生成后 48 小时内未使用、或连续 30 天未使用会自动失效。</p>
<p class="meta"><b>预览</b>：按下载时间由近到远看图、可滑动切换，左下角显示图片 ID（自传图为文件名前 6 位）；「删除」会拉黑并同步清掉其他目录的同 ID 副本；「魔术师」全局清理所有目录和备份目录中已拉黑的采集图，任务运行中会暂缓。</p>
<p class="meta"><b>清理自传图</b>：设置里开启后，删除自传图或点魔术师时会按内容指纹同步清理其他目录里的相同自传图（采集图不受影响）；关闭时只清理采集图。</p>
<p class="meta"><b>深度坏图扫描</b>：设置里开启后，魔术师会逐张解码检测图片底部绿条并清理；图片多或机器配置低时会很慢，检测转后台执行并可看进度。关闭时只按图片尾标记判断损坏，速度快。</p>
<p class="meta"><b>采集任务</b>：周几全不选=单次、勾选=每周定时；按接口顺序下载、只取原图，已下载 ID 记入 <code>imageid.list.txt</code>（该文件只记录当前存在的图片，删图时自动移除对应 ID）；任务开始前自动补拉黑外部删除的图并清理其失效记录；无 API Key 时强制仅 SFW。</p>
<p class="meta"><b>压缩任务</b>：源目录图片转 JPG，短边超限则缩小、体积超限则降质，填写备份目录则原图备份一次（留空则不备份）；采集图备份时同步登记进备份目录的 <code>imageid.list.txt</code>（索引=该目录现存图片，删图时自动移除）。用系统 ffmpeg。源目录与备份目录需在应用权限中授权。</p>
<p class="meta"><b>一致性体检</b>：设置页可只读检查黑名单、下载记录与图片文件的偏差，不改动任何文件。</p>
<p class="meta">接口 <a href="$base/_apis">/_apis</a> · 健康检查 <a href="$base/_health">/_health</a></p>
</div></div></div>
</section>
</main></div>
<div id="mfCfm" class="cfm" style="display:none"><div class="cfmcard">
<div class="cfmt" id="mfCfmt"></div><div class="cfmd" id="mfCfmd"></div>
<div class="cfmact"><button id="mfNo" type="button">取消</button>
<button id="mfYes" class="danger" type="button">开始</button></div></div></div>
<script>
var BASE='$base', GATEWAY=$gateway, DIRECT='$direct', PORT=$port, CLEANUP_UPLOADS=$cleanupuploads, DEEP_SCAN_ENABLED=$deepenabled;
var TDEF=$tdef, CDEF=$cdef;
/* two-column nav: switch panels, remember last tab */
function switchTab(p){
  var navs=document.querySelectorAll('#nav a'),ps=document.querySelectorAll('.panel');
  for(var i=0;i<navs.length;i++)navs[i].classList.toggle('on',navs[i].getAttribute('data-p')===p);
  for(var j=0;j<ps.length;j++)ps[j].classList.toggle('on',ps[j].id==='panel-'+p);
  try{localStorage.setItem('ranpix_tab',p)}catch(e){}
  /* 卡片内滚动方案：切回面板时把它的内容滚动区复位到顶部 */
  var active=document.querySelector('.panel.on');
  if(active){var b=active.querySelector('.card-body,.help-body');if(b)b.scrollTop=0;}
}
(function(){
  var navs=document.querySelectorAll('#nav a');
  for(var i=0;i<navs.length;i++)(function(a){
    a.onclick=function(){switchTab(a.getAttribute('data-p'));};
  })(navs[i]);
  var last='run';try{last=localStorage.getItem('ranpix_tab')||'run'}catch(e){}
  if(!document.getElementById('panel-'+last))last='run';
  /* 手机端已取消独立「使用说明」标签，历史记录里停在 help 的回落到设置页 */
  if(last==='help'&&window.matchMedia&&window.matchMedia('(max-width:900px)').matches)last='set';
  switchTab(last);
  /* 设置页折叠的「使用说明」复用独立面板正文，避免两处维护同一份文案 */
  var hs=document.querySelector('#panel-help .help-body'),hd=document.getElementById('mhelpbody');
  if(hs&&hd)hd.innerHTML=hs.innerHTML;
})();
function msg(t,c){var e=document.getElementById('msg');e.textContent=t;e.className=c||'';}
function gwUrl(p){return location.protocol+'//'+location.host+BASE+'/'+p;}
/* Shareable URL: follow whatever host the user is currently visiting, but
   always land on the token-free TCP port. A /app/<app>/ gateway URL only
   works inside an authenticated fnOS session and answers `invalid token`
   everywhere else. DIRECT (server-injected LAN address) is just a fallback
   for loopback / malformed hostnames. */
function directUrl(p){
  var h=location.hostname;
  if(!h||h==='127.0.0.1'||h==='localhost'||h==='::1'||h==='0.0.0.0')return DIRECT+'/'+p;
  if(h.indexOf(':')>=0&&h.charAt(0)!=='[')h='['+h+']';
  if(location.port===String(PORT))return location.origin+BASE+'/'+p;
  return location.protocol+'//'+h+':'+PORT+'/'+p;
}
/* In-app preview. The fnOS mobile App embeds us in an iframe/WebView that
   blocks target=_blank, so show the image in a lightbox inside this page.
   Gateway URL is tried first (same-origin, carries the App session); if it
   is rejected, fall back to the token-free LAN URL. */
var pvEl=null,pvP='',pvStage=0,pvSeq=0,pvIdx=0,pvTotal=0,pvRot=0,pvRotAnchor=-1;
var pvSwitchTimer=null,pvLabelCtl=null;var PV_SWITCH_MS=220;var pvEpoch=0,pvBusy=false;
var PV_NOREMIND='ranpix_del_noremind';
var PV_ICO_FS='<svg viewBox="0 0 24 24"><path d="M3.75 3.75v4.5m0-4.5h4.5m-4.5 0L9 9M3.75 20.25v-4.5m0 4.5h4.5m-4.5 0L9 15M20.25 3.75h-4.5m4.5 0v4.5m0-4.5L15 9m5.25 11.25h-4.5m4.5 0v-4.5m0 4.5L15 15"/></svg>',
 PV_ICO_FSEXIT='<svg viewBox="0 0 24 24"><path d="M9 9V4.5M9 9H4.5M9 9 3.75 3.75M9 15v4.5M9 15H4.5M9 15l-5.25 5.25M15 9h4.5M15 9V4.5M15 9l5.25-5.25M15 15h4.5M15 15v4.5m0-4.5 5.25 5.25"/></svg>',
 PV_ICO_X='<svg viewBox="0 0 24 24"><path d="M6 6l12 12M18 6L6 18"/></svg>',
 PV_ICO_MAGIC='<svg viewBox="0 0 24 24"><path d="M9.813 15.904 9 18.75l-.813-2.846a4.5 4.5 0 0 0-3.09-3.09L2.25 12l2.846-.813a4.5 4.5 0 0 0 3.09-3.09L9 5.25l.813 2.846a4.5 4.5 0 0 0 3.09 3.09L15.75 12l-2.846.813a4.5 4.5 0 0 0-3.09 3.09ZM18.259 8.715 18 9.75l-.259-1.035a3.375 3.375 0 0 0-2.455-2.456L14.25 6l1.036-.259a3.375 3.375 0 0 0 2.455-2.456L18 2.25l.259 1.035a3.375 3.375 0 0 0 2.456 2.456L21.75 6l-1.035.259a3.375 3.375 0 0 0-2.456 2.456ZM16.894 20.567 16.5 21.75l-.394-1.183a2.25 2.25 0 0 0-1.423-1.423L13.5 18.75l1.183-.394a2.25 2.25 0 0 0 1.423-1.423l.394-1.183.394 1.183a2.25 2.25 0 0 0 1.423 1.423l1.183.394-1.183.394a2.25 2.25 0 0 0-1.423 1.423Z"/></svg>',
 PV_ICO_DEL='<svg viewBox="0 0 24 24"><path d="m14.74 9-.346 9m-4.788 0L9.26 9m9.968-3.21c.342.052.682.107 1.022.166m-1.022-.165L18.16 19.673a2.25 2.25 0 0 1-2.244 2.077H8.084a2.25 2.25 0 0 1-2.244-2.077L4.772 5.79m14.456 0a48.108 48.108 0 0 0-3.478-.397m-12 .562c.34-.059.68-.114 1.022-.165m0 0a48.11 48.11 0 0 1 3.478-.397m7.5 0v-.916c0-1.18-.91-2.164-2.09-2.201a51.964 51.964 0 0 0-3.32 0c-1.18.037-2.09 1.022-2.09 2.201v.916m7.5 0a48.667 48.667 0 0 0-7.5 0"/></svg>',
 PV_ICO_PREV='<svg viewBox="0 0 24 24"><path d="M15 5l-7 7 7 7"/></svg>',
 PV_ICO_NEXT='<svg viewBox="0 0 24 24"><path d="M9 5l7 7-7 7"/></svg>',
 PV_ICO_ROT='<svg viewBox="0 0 24 24"><path d="m15 15 6-6m0 0-6-6m6 6H9a6 6 0 0 0 0 12h3"/></svg>',
 PV_ICO_ROT_CCW='<svg viewBox="0 0 24 24"><path d="M9 15 3 9m0 0 6-6M3 9h12a6 6 0 0 1 0 12h-3"/></svg>';
 PV_ICO_SAVE='<svg viewBox="0 0 24 24"><path d="m4.5 12.75 6 6 9-13.5"/></svg>';
PV_ICO_MOVE='<svg viewBox="0 0 24 24"><path d="M21 13v6a2 2 0 0 1-2 2H5a2 2 0 0 1-2-2V5a2 2 0 0 1 2-2h6m10 0l-9 9m3-9h6v6"/></svg>';
PV_ICO_INFO='<svg viewBox="0 0 24 24"><path d="M12 10v10"/><circle cx="12" cy="5" r="1.6" fill="currentColor" stroke="none"/></svg>';
var TICO_TOGGLE='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M2.25 12c0-5.385 4.365-9.75 9.75-9.75s9.75 4.365 9.75 9.75-4.365 9.75-9.75 9.75S2.25 17.385 2.25 12ZM9 8.25a.75.75 0 0 0-.75.75v6c0 .414.336.75.75.75h.75a.75.75 0 0 0 .75-.75V9a.75.75 0 0 0-.75-.75H9Zm5.25 0a.75.75 0 0 0-.75.75v6c0 .414.336.75.75.75H15a.75.75 0 0 0 .75-.75V9a.75.75 0 0 0-.75-.75h-.75Z" clip-rule="evenodd"/></svg>';
var TICO_RUN='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M4.5 5.653c0-1.427 1.529-2.33 2.779-1.643l11.54 6.347c1.295.712 1.295 2.573 0 3.286L7.28 19.99c-1.25.687-2.779-.217-2.779-1.643V5.653Z" clip-rule="evenodd"/></svg>';
var TICO_STOP='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M2.25 12c0-5.385 4.365-9.75 9.75-9.75s9.75 4.365 9.75 9.75-4.365 9.75-9.75 9.75S2.25 17.385 2.25 12Zm6-2.438c0-.724.588-1.312 1.313-1.312h4.874c.725 0 1.313.588 1.313 1.313v4.874c0 .725-.588 1.313-1.313 1.313H9.564a1.312 1.312 0 0 1-1.313-1.313V9.564Z" clip-rule="evenodd"/></svg>';
var TICO_MINUS='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M12 2.25c-5.385 0-9.75 4.365-9.75 9.75s4.365 9.75 9.75 9.75 9.75-4.365 9.75-9.75S17.385 2.25 12 2.25Zm3 10.5a.75.75 0 0 0 0-1.5H9a.75.75 0 0 0 0 1.5h6Z" clip-rule="evenodd"/></svg>';
var TICO_CHECK='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M2.25 12c0-5.385 4.365-9.75 9.75-9.75s9.75 4.365 9.75 9.75-4.365 9.75-9.75 9.75S2.25 17.385 2.25 12Zm13.36-1.814a.75.75 0 1 0-1.22-.872l-3.236 4.53L9.53 12.22a.75.75 0 0 0-1.06 1.06l2.25 2.25a.75.75 0 0 0 1.14-.094l3.75-5.25Z" clip-rule="evenodd"/></svg>';
var TICO_CLOUDDL='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M10.5 3.75a6 6 0 0 0-5.98 6.496A5.25 5.25 0 0 0 6.75 20.25H18a4.5 4.5 0 0 0 2.206-8.423 3.75 3.75 0 0 0-4.133-4.303A6.001 6.001 0 0 0 10.5 3.75Zm2.25 6a.75.75 0 0 0-1.5 0v4.94l-1.72-1.72a.75.75 0 0 0-1.06 1.06l3 3a.75.75 0 0 0 1.06 0l3-3a.75.75 0 1 0-1.06-1.06l-1.72 1.72V9.75Z" clip-rule="evenodd"/></svg>';
var TICO_EDIT='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M21.731 2.269a2.625 2.625 0 0 0-3.712 0l-1.157 1.157 3.712 3.712 1.157-1.157a2.625 2.625 0 0 0 0-3.712ZM19.513 8.199l-3.712-3.712-12.15 12.15a5.25 5.25 0 0 0-1.32 2.214l-.8 2.685a.75.75 0 0 0 .933.933l2.685-.8a5.25 5.25 0 0 0 2.214-1.32L19.513 8.2Z"/></svg>';
var TICO_LOG='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M5.625 1.5c-1.036 0-1.875.84-1.875 1.875v17.25c0 1.035.84 1.875 1.875 1.875h12.75c1.035 0 1.875-.84 1.875-1.875V12.75A3.75 3.75 0 0 0 16.5 9h-1.875a1.875 1.875 0 0 1-1.875-1.875V5.25A3.75 3.75 0 0 0 9 1.5H5.625ZM7.5 15a.75.75 0 0 1 .75-.75h7.5a.75.75 0 0 1 0 1.5h-7.5A.75.75 0 0 1 7.5 15Zm.75 2.25a.75.75 0 0 0 0 1.5H12a.75.75 0 0 0 0-1.5H8.25Z" clip-rule="evenodd"/><path d="M12.971 1.816A5.23 5.23 0 0 1 14.25 5.25v1.875c0 .207.168.375.375.375H16.5a5.23 5.23 0 0 1 3.434 1.279 9.768 9.768 0 0 0-6.963-6.963Z"/></svg>';
var TICO_DEL='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M16.5 4.478v.227a48.816 48.816 0 0 1 3.878.512.75.75 0 1 1-.256 1.478l-.209-.035-1.005 13.07a3 3 0 0 1-2.991 2.77H8.084a3 3 0 0 1-2.991-2.77L4.087 6.66l-.209.035a.75.75 0 0 1-.256-1.478A48.567 48.567 0 0 1 7.5 4.705v-.227c0-1.564 1.213-2.9 2.816-2.951a52.662 52.662 0 0 1 3.369 0c1.603.051 2.815 1.387 2.815 2.951Zm-6.136-1.452a51.196 51.196 0 0 1 3.273 0C14.39 3.05 15 3.684 15 4.478v.113a49.488 49.488 0 0 0-6 0v-.113c0-.794.609-1.428 1.364-1.452Zm-.355 5.945a.75.75 0 1 0-1.5.058l.347 9a.75.75 0 1 0 1.499-.058l-.346-9Zm5.48.058a.75.75 0 1 0-1.498-.058l-.347 9a.75.75 0 0 0 1.5.058l.345-9Z" clip-rule="evenodd"/></svg>';
var TICO_PAUSE='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M6 3a1 1 0 0 1 1 1v16a1 1 0 1 1-2 0V4a1 1 0 0 1 1-1Zm12 0a1 1 0 0 1 1 1v16a1 1 0 1 1-2 0V4a1 1 0 0 1 1-1Z" clip-rule="evenodd"/></svg>';
var TICO_PROGRESS='<svg class="ai" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path fill-rule="evenodd" d="M4.755 10.059a7.5 7.5 0 0 1 12.548-3.364l1.903 1.903h-3.183a.75.75 0 0 0 0 1.5h4.667a.75.75 0 0 0 .75-.75V4.356a.75.75 0 0 0-1.5 0v1.852l-1.88-1.88a9 9 0 0 0-15.052 4.037.75.75 0 0 0 1.457.346Zm10.49 3.882a7.5 7.5 0 0 1-12.548 3.364l-1.903-1.903h3.183a.75.75 0 0 0 0-1.5H3.33a.75.75 0 0 0-.75.75v4.292a.75.75 0 0 0 1.5 0v-1.852l1.88 1.88a9 9 0 0 0 15.052-4.037.75.75 0 0 0-1.457-.346Z" clip-rule="evenodd"/></svg>';
function pvClose(){document.body.classList.remove('pv-open');if(pvEl&&pvEl.parentNode){pvEl.parentNode.removeChild(pvEl)}pvEl=null;pvRot=0;}
/* 旋转后顶栏/底栏同宽：以底栏四按钮的实际宽度为准，避免两栏过宽 */
function pvSyncRotBar(){
  if(!pvEl)return;
  var bar=pvEl.querySelector('.bar'),foot=pvEl.querySelector('.foot');
  if(!bar||!foot)return;
  /* 手机旋转态、电脑端全屏：胶囊顶栏/底栏同宽，均以底栏按钮为准 */
  var desktop=window.matchMedia&&window.matchMedia('(min-width:901px)').matches;
  var desktopFull=pvEl.classList.contains('full')&&desktop;
  /* 电脑窗口预览旋转时底栏保持原宽，不走胶囊同宽分支；手机旋转与电脑全屏仍同宽 */
  if((!desktop&&(pvRot===90||pvRot===270))||desktopFull){
    /* 底栏保持 max-content 自然宽度（按钮必在一行），顶栏取同宽 */
    foot.style.width='';bar.style.width='';
    var w=foot.offsetWidth;
    bar.style.width=w+'px';
  }else{bar.style.width='';foot.style.width='';}
}
/* 电脑全屏：左右切图按钮贴图片实际绘制区两侧，居中对齐；其余模式回退 CSS 静态定位 */
function pvSyncNav(){
  if(!pvEl)return;
  var a=pvEl.querySelector('#pvNavPrev'),b=pvEl.querySelector('#pvNavNext'),
      img=document.getElementById('pvImg'),card=pvEl.querySelector('.card');
  if(!a||!b||!img||!card)return;
  var clear=function(){[a,b].forEach(function(e){e.style.left='';e.style.top='';e.style.right='';});};
  if(!pvEl.classList.contains('full')){clear();return;}
  var mobile=window.matchMedia&&window.matchMedia('(max-width:900px)').matches;
  if(!mobile){
    /* 电脑全屏：按视口 rect 贴图片两侧 */
    var ir=img.getBoundingClientRect(),cr=card.getBoundingClientRect();
    if(!ir.width||!ir.height){clear();return;}
    var cy=Math.round(ir.top-cr.top+ir.height/2);
    a.style.left=Math.round(ir.left-cr.left+14)+'px';a.style.top=cy+'px';a.style.right='auto';
    b.style.left=Math.round(ir.right-cr.left-14-b.offsetWidth)+'px';b.style.top=cy+'px';b.style.right='auto';
    return;
  }
  /* 手机端：按 offset 链（不受旋转 transform 影响）+ contain 绘制区贴两侧 */
  var bw=img.offsetWidth,bh=img.offsetHeight;
  if(!bw||!bh){clear();return;}
  var nw=img.naturalWidth||bw,nh=img.naturalHeight||bh;
  var s=Math.min(bw/nw,bh/nh),dw=nw*s,dh=nh*s;
  var ox=0,oy=0,n=img;
  while(n&&n!==card){ox+=n.offsetLeft;oy+=n.offsetTop;n=n.offsetParent;}
  if(n!==card){clear();return;}
  var ix=ox+(bw-dw)/2,iy=oy+(bh-dh)/2,cy2=Math.round(iy+dh/2);
  a.style.left=Math.round(ix+10)+'px';a.style.top=cy2+'px';a.style.right='auto';
  b.style.left=Math.round(ix+dw-10-b.offsetWidth)+'px';b.style.top=cy2+'px';b.style.right='auto';
}
/* 手机端信息卡片：竖屏贴图片绘制区底边、旋转态避开底栏胶囊（不再固定屏幕底边） */
function pvSyncInfoCard(){
  if(!pvEl)return;
  var box=document.getElementById('pvInfoBox');
  if(!box||box.style.display==='none')return;
  var card=box.querySelector('.cfmcard'),img=document.getElementById('pvImg'),foot=pvEl.querySelector('.foot');
  if(!card||!img||!foot)return;
  var mobile=window.matchMedia&&window.matchMedia('(max-width:900px)').matches;
  if(!mobile)return;   /* 电脑端沿用 pvInfoOpen 角标对齐 + CSS 底边距 */
  var gap=10,mb;
  if(pvRot===90||pvRot===270){
    /* 旋转态：浮层已随卡片旋转，用未变换的 offset 尺寸按 contain 算图片绘制区底边 */
    var bw=img.offsetWidth,bh=box.offsetHeight;
    if(!bw||!bh){card.style.marginBottom='';return;}
    var nw=img.naturalWidth||bw,nh=img.naturalHeight||bh;
    var sc=Math.min(bw/nw,bh/nh),dh=nh*sc;
    mb=bh-((bh+dh)/2)+gap;
    /* 底栏胶囊 bottom:12px + 高 48px，再留 10px 间隙；quiet 隐藏底栏时不限制 */
    if(foot.offsetHeight>0)mb=Math.max(mb,60+gap);
  }else{
    /* 竖屏：图片按 contain 居中，取实际绘制矩形底边；不低于底栏顶部 */
    var ir=img.getBoundingClientRect(),br=box.getBoundingClientRect(),fr=foot.getBoundingClientRect();
    if(!ir.height){card.style.marginBottom='';return;}
    mb=br.bottom-Math.min(ir.bottom,fr.height>0?fr.top:br.bottom)+gap;
    if(fr.height>0)mb=Math.max(mb,br.bottom-fr.top+gap);
  }
  card.style.marginBottom=Math.round(Math.max(0,mb))+'px';
}
/* 手机端：角标贴合图片实际绘制区域四角（用 offset 定位，不受旋转 transform 影响） */
function pvSyncBadges(){
  if(!pvEl)return;
  pvSyncNav();
  pvSyncInfoCard();
  var t=document.getElementById('pvTitle'),x=document.getElementById('pvX'),i=document.getElementById('pvIdx'),d=document.getElementById('pvId'),img=document.getElementById('pvImg');
  if(!t||!x||!i||!d||!img)return;
  var clear=function(){[t,x,i,d].forEach(function(e){e.style.left='';e.style.top='';e.style.right='';e.style.bottom='';});};
  var mobile=window.matchMedia&&window.matchMedia('(max-width:900px)').matches;
  var full=pvEl.classList.contains('full');
  /* 电脑窗口预览：角标挂在滚动容器外的 bwrap 上，CSS 静态贴图片区四角，滚动时天然静止 */
  if(!mobile&&!full){clear();return;}
  var wrap=pvEl.querySelector('.bwrap'),bw=img.offsetWidth,bh=img.offsetHeight;
  if(!wrap||!bw||!bh){clear();return;}
  var px,py,dw,dh;
  if(full&&!mobile){
    /* 电脑全屏：图片在视口内居中留白，按实际绘制矩形贴角（此模式不旋转，rect 即局部坐标） */
    var ir=img.getBoundingClientRect(),wr=wrap.getBoundingClientRect();
    px=ir.left-wr.left;py=ir.top-wr.top;dw=ir.width;dh=ir.height;
  }else{
    /* 手机端：bwrap 与图片区同框，但图片等比缩放后四周可能有留白，按实际绘制区贴角 */
    var nw=img.naturalWidth||bw,nh=img.naturalHeight||bh;
    var s=Math.min(bw/nw,bh/nh);dw=nw*s;dh=nh*s;
    px=img.offsetLeft+(bw-dw)/2;py=img.offsetTop+(bh-dh)/2;
  }
  var place=function(e,l,p){e.style.left=Math.round(l)+'px';e.style.top=Math.round(p)+'px';e.style.right='auto';e.style.bottom='auto';};
  place(t,px+8,py+8);
  place(x,px+dw-8-x.offsetWidth,py+8);
  place(d,px+8,py+dh-8-d.offsetHeight);
  place(i,px+dw-8-i.offsetWidth,py+dh-8-i.offsetHeight);
}
/* 旋转图标：电脑端两按钮常驻、图标固定（累加±90）；手机端沿用三态（转后只留一个还原按钮） */
function pvSyncRotIcons(){
  var cw=document.getElementById('pvRot'),ccw=document.getElementById('pvRotCcw');
  var sv=document.getElementById('pvSaveRot');if(sv)sv.style.display=pvRot?'':'none';
  if(!cw||!ccw)return;
  var desktop=window.matchMedia&&window.matchMedia('(min-width:901px)').matches;
  if(desktop){
    cw.innerHTML=PV_ICO_ROT;cw.title='向右旋转90°';cw.style.display='';
    ccw.innerHTML=PV_ICO_ROT_CCW;ccw.title='向左旋转90°';ccw.style.display='';
    return;
  }
  /* 手机端三态：未转两按钮都在；转后只留一个、图标换成反向箭头（点它还原） */
  if(pvRot===90){
    cw.innerHTML=PV_ICO_ROT_CCW;cw.title='还原方向';cw.style.display='';
    ccw.style.display='none';
  }else if(pvRot===270){
    ccw.innerHTML=PV_ICO_ROT;ccw.title='还原方向';ccw.style.display='';
    cw.style.display='none';
  }else{
    cw.innerHTML=PV_ICO_ROT;cw.title='顺时针旋转90°';cw.style.display='';
    ccw.innerHTML=PV_ICO_ROT_CCW;ccw.title='逆时针旋转90°';ccw.style.display='';
  }
}
/* 清除电脑端「只转图片」写入的内联样式，恢复常规布局 */
function pvClearDeskRot(){
  if(!pvEl)return;
  var body=pvEl.querySelector('.body'),frame=pvEl.querySelector('.frame'),img=document.getElementById('pvImg');
  if(body)body.style.height='';
  if(frame){
    frame.style.position='';frame.style.left='';frame.style.top='';frame.style.width='';
    frame.style.height='';frame.style.overflow='';frame.style.display='';
    frame.style.alignItems='';frame.style.justifyContent='';frame.style.padding='';
  }
  if(img){
    img.style.width='';img.style.height='';img.style.maxWidth='';img.style.maxHeight='';
    img.style.margin='';img.style.marginLeft='';img.style.marginRight='';
    img.style.transform='';img.style.transformOrigin='';
  }
}
function pvApplyRot(){
  if(!pvEl)return;
  pvEl.classList.remove('rot90','rot180','rot270');
  pvClearDeskRot();
  var img=document.getElementById('pvImg');
  var body=pvEl.querySelector('.body'),frame=pvEl.querySelector('.frame');
  var desktop=window.matchMedia&&window.matchMedia('(min-width:901px)').matches;
  if(desktop&&pvRot&&img&&body&&frame){
    /* 电脑端：只旋转图片本体，顶栏/底栏/角标/切图按钮保持正立。
       关键：去掉旧版 frame padding / 宽度减 28 / 高度减 100 的人为内缩（宽白边的来源），
       旋转后按与旋转前一致的铺满规则重算尺寸，做到贴边。 */
    var full=pvEl.classList.contains('full');
    var nw=img.naturalWidth||1,nh=img.naturalHeight||1;
    var vert=(pvRot===90||pvRot===270);
    var vw=vert?nh:nw, vh=vert?nw:nh;   /* 旋转后视觉宽高 */
    var aw=Math.max(1,body.clientWidth),ah=Math.max(1,body.clientHeight);
    /* 窗口预览：旋转前图片是宽度撑满，旋转后同样按宽度撑满（左右贴边），高度按比例。
       注意不能用旋转前已被图片撑起的 body.clientHeight 做 contain——那一转就会越缩越小。
       全屏预览：内容区高度固定，按 contain 铺满（至少一边贴边），和旋转前表现一致。 */
    var s=full?Math.min(aw/vw, ah/vh):aw/vw;
    var showH=Math.round(vh*s);
    if(!full){
      /* 窗口预览：旋转后内容区贴合图片视觉高度（不再固定 innerHeight-40 留下大片空白）。
         超高时截到视口高度，靠 body 滚动看全，避免顶部溢出滚不到。 */
      var cap=Math.max(120,window.innerHeight-40);
      body.style.height=Math.min(showH,cap)+'px';
    }
    frame.style.position='absolute';frame.style.left='0';frame.style.top='0';
    frame.style.width='100%';frame.style.height='100%';frame.style.overflow='visible';
    frame.style.display='flex';
    frame.style.alignItems=(!full&&showH>body.clientHeight)?'flex-start':'center';
    frame.style.justifyContent='center';
    frame.style.padding='0';
    img.style.width=Math.round(nw*s)+'px';img.style.height=Math.round(nh*s)+'px';
    img.style.maxWidth='none';img.style.maxHeight='none';
    img.style.margin='0';img.style.marginLeft='0';img.style.marginRight='0';
    img.style.transformOrigin='center center';
    img.style.transform='rotate('+pvRot+'deg)';
  }else if(pvRot){
    /* 手机端：沿用整卡旋转 */
    pvEl.classList.add('rot'+pvRot);
  }
  pvSyncRotIcons();
  setTimeout(function(){pvSyncScroll();pvSyncRotBar();pvSyncBadges();},0);
}
/* 保存方向：把当前预览图 (cat=pvP,i=pvIdx) 按停留角度物理旋转写回硬盘，
   采集图会联动所有分类/备份副本。成功后重置 CSS 旋转并重新加载，避免视觉重复旋转。 */
/* 移动到：弹出分类下拉，选目标后把当前图（仅这一张）移到该分类，
   采集图的 imageid.list.txt 记录同步跟随，不当成删除。 */
function pvJumpOpen(){
  var box=document.getElementById('pvJumpBox');if(!box||!pvEl)return;
  var inp=document.getElementById('pvJumpIn');
  document.getElementById('pvJumpHint').textContent=pvTotal?('共 '+pvTotal+' 张，输入 1 到 '+pvTotal):'该分类暂无图片';
  inp.value=pvTotal?String((pvIdx%pvTotal)+1):'1';
  inp.min='1';inp.max=pvTotal?String(pvTotal):'1';
  box.style.display='flex';
  setTimeout(function(){try{inp.focus();inp.select();}catch(e){}},0);
}
function pvJumpDo(){
  var box=document.getElementById('pvJumpBox'),inp=document.getElementById('pvJumpIn');
  if(!box||!inp)return;
  var n=parseInt(inp.value,10);
  if(!pvTotal||!n||n<1||n>pvTotal){msg('请输入 1 到 '+pvTotal+' 之间的序号','warn');return;}
  box.style.display='none';
  pvIdx=n-1;pvRotAnchor=-1;pvLoad();
}
var pvInfoShownAt=0;  /* 信息卡片打开时刻：避免触发手势的合成 click 立刻关闭 */
function pvInfoOpen(){
  var box=document.getElementById('pvInfoBox'),body=document.getElementById('pvInfoBody');
  if(!box||!body||!pvEl)return;
  body.textContent='读取中…';box.style.display='flex';pvInfoShownAt=Date.now();
  /* 先清除上次留下的 inline 底边距：旋转/全屏状态由 CSS 状态类控制，
     若沿用旧值会把卡片顶到图片顶边或与底栏重叠（下午修好后的问题根因）。 */
  var card=box.querySelector('.cfmcard');
  if(card)card.style.marginBottom='';
  /* 仅非旋转的窗口预览：按左下角图片ID角标实测底边对齐（全屏底栏高，交给 CSS 的 96px） */
  var badge=document.getElementById('pvId');
  if(card&&badge&&!pvRot&&!pvEl.classList.contains('full')&&badge.getBoundingClientRect().height>0){
    var bb=box.getBoundingClientRect(),gb=badge.getBoundingClientRect();
    card.style.marginBottom=Math.max(0,Math.round(bb.bottom-gb.bottom))+'px';
  }
  pvSyncInfoCard();
  fetch(BASE+'/_preview_info?cat='+encodeURIComponent(pvP)+'&i='+pvIdx+'&_='+Date.now())
   .then(function(r){return r.json()}).then(function(j){
     if(!j||!j.ok){body.textContent='无法读取图片信息';return;}
     var kb=j.size?((j.size+1023)/1024):0;
     var size=(kb>=1024?(kb/1024).toFixed(2)+' MB':kb.toFixed(0)+' KB');
     var dim=(j.width&&j.height)?(j.width+' × '+j.height):'未知';
    body.textContent='';
    [j.name,'PX : '+dim,'SIZE : '+size].forEach(function(v){
      var d=document.createElement('div');d.style.marginBottom='6px';
       d.textContent=v;body.appendChild(d);
     });
   }).catch(function(){body.textContent='无法读取图片信息';});
}
function pvMoveOpen(){
  var box=document.getElementById('pvMoveBox');if(!box||!pvEl)return;
  var btn=document.getElementById('pvMove');if(btn.disabled)return;
  fetch(BASE+'/_apis').then(function(r){return r.json()}).then(function(j){
    if(!j||!j.ok&&!j.apis){msg('读取分类列表失败','warn');return;}
    var set=document.getElementById('pvMoveSel'),opts=document.getElementById('pvMoveSelOpts'),cur=document.getElementById('pvMoveSelCur');
    opts.innerHTML='';set.setAttribute('data-v','');cur.textContent='选择目标分类';set.classList.remove('open');
    var names=Object.keys(j.apis||{}).map(function(k){return k.replace(/^[/]/,'');})
      .filter(function(n){return n&&n!==pvP;}).sort();
    if(!names.length){msg('没有其他分类可移动','warn');return;}
    names.forEach(function(n){
      var o=document.createElement('div');o.className='topt';o.setAttribute('data-v',n);
      o.textContent='/'+n+' ('+(j.apis['/'+n]||0)+' 张)';
      o.onclick=function(e){e.stopPropagation();set.setAttribute('data-v',n);cur.textContent=o.textContent;
        var all=opts.querySelectorAll('.topt');for(var k=0;k<all.length;k++)all[k].classList.toggle('on',all[k]===o);
        set.classList.remove('open');};
      opts.appendChild(o);
    });
    box.style.display='flex';
  }).catch(function(e){msg('读取分类列表失败：'+e,'warn')});
}
function pvMoveDo(){
  var set=document.getElementById('pvMoveSel'),box=document.getElementById('pvMoveBox');
  var target=set&&set.getAttribute('data-v');
  if(!target){msg('请先选择目标分类','warn');return;}
  var btn=document.getElementById('pvMove');
  box.style.display='none';btn.disabled=true;
  pvBusy=true;
  if(pvSwitchTimer){clearTimeout(pvSwitchTimer);pvSwitchTimer=null;}
  pvClearImg();   /* 请求发出即清旧画面，不等后端完成文件移动 */
  fetch(BASE+'/_image/move',{method:'POST',
    headers:{'Content-Type':'application/x-www-form-urlencoded'},
    body:'cat='+encodeURIComponent(pvP)+'&i='+pvIdx+'&to='+encodeURIComponent(target)})
   .then(function(r){return r.json()}).then(function(j){
     pvBusy=false;
     btn.disabled=false;
     if(!j.ok){msg('移动失败：'+(j.error||'未知错误'),'warn');pvLoad();return;}
     if(typeof j.total==='number')pvTotal=j.total;
     else if(pvTotal>0)pvTotal=Math.max(0,pvTotal-1);
     if(pvRotAnchor>=0){pvIdx=pvRotAnchor;pvRotAnchor=-1;}
     else if(typeof j.new_index==='number')pvIdx=j.new_index;
     pvEpoch++;   /* 世代偏移：后续「上一张」不再命中移动前缓存的旧图 */
     /* 移动只是切到下一张：保留当前视觉旋转状态，与上一张/下一张切图行为一致。
        只有「保存方向」成功后才复位 pvRot（那时图片已物理旋转写回）。 */
     pvApplyRot();
     pvLoad(true);
     msg('已移动到 /'+j.to+'：'+j.moved);
   }).catch(function(e){pvBusy=false;btn.disabled=false;msg('请求失败：'+e,'warn');pvLoad();});
}
function pvSaveRot(){
  if(!pvEl||!pvRot)return;
  var btn=document.getElementById('pvSaveRot');if(!btn||btn.disabled)return;
  var deg=pvRot,beforeIdx=(pvRotAnchor>=0?pvRotAnchor:pvIdx);
  var run=function(){
    var old=btn.title||'保存方向';btn.disabled=true;btn.title='保存中…';
    fetch(BASE+'/_image/rotate',{method:'POST',
      headers:{'Content-Type':'application/x-www-form-urlencoded'},
      body:'cat='+encodeURIComponent(pvP)+'&i='+pvIdx+'&deg='+deg})
     .then(function(r){return r.json()}).then(function(j){
       btn.disabled=false;btn.title=old;
       if(!j.ok){msg('保存方向失败：'+(j.error||'未知错误'),'warn');return;}
       /* 文件已按 deg 转好：mtime 变了会让它在「最近下载」里换位，
          用后端返回的新下标定位回同一张图，避免「跳图」 */
       if(typeof j.new_index==='number')pvIdx=j.new_index;
       /* 记住旋转前的位置：旋转把 mtime 改成当前时间，图片在 mtime-desc 序列里跳到最前；
          随后若移动这张图，应回到「旋转前那张图的下一张」，而不是物理序列的第一张。 */
       pvRotAnchor=beforeIdx;
       pvRot=0;pvApplyRot();
       loadImgFresh();
       msg('方向已保存到图片'+(j.rotated>1?('（含 '+j.rotated+' 个副本）'):'')+(j.failed&&j.failed.length?('，'+j.failed.length+' 个副本失败'):''));
     }).catch(function(e){btn.disabled=false;btn.title=old;msg('请求失败：'+e,'warn')});
  };
  run();
}
/* 换一张带全新时间戳的 URL 强制浏览器取回磁盘上刚旋转过的文件 */
function loadImgFresh(){
  var img=document.getElementById('pvImg');if(!img)return;
  pvClearImg();
  pvEpoch++;
  pvStage=0;pvSeq++;var seq=pvSeq;
  img.src=gwUrl(pvP)+'?order=recent&i='+pvIdx+'&_='+Date.now()+'-'+seq;
}

function pvRotate(dir){
  /* 电脑/手机分开：判定与 pvApplyRot/pvSyncRotIcons 一致，用 min-width:901px 媒体查询
     （不再用 innerWidth>900，手机横持宽度>900 会被误判成桌面）。
     电脑端：每次累加±90°（dir=90/270，270 即 -90°），可连续转到 180/270 再回 0。
     手机端：三态——点本方向进入该旋转态，再点一次还原；可从另一方向直接切换。 */
  var desktop=window.matchMedia&&window.matchMedia('(min-width:901px)').matches;
  if(desktop){
    pvRot=(pvRot+dir)%360;
  }else{
    pvRot=(pvRot===dir)?0:dir;
  }
  pvApplyRot();
}
/* 全屏看图：切换弹层铺满视口；按钮图标在「展开/收起」间切换 */
function pvFullToggle(){
  if(!pvEl)return;
  var on=pvEl.classList.toggle('full');
  pvEl.classList.remove('quiet');  /* 进出全屏时恢复悬浮元素，避免把沉浸态带出去 */
  var b=document.getElementById('pvFull');if(b){b.innerHTML=on?PV_ICO_FSEXIT:PV_ICO_FS;b.title=on?'退出全屏':'全屏';}
  if(pvRot)pvApplyRot();  /* 旋转态下内容区尺寸变了，重算图片 contain */
  setTimeout(function(){pvSyncScroll();pvSyncRotBar();pvSyncBadges();},0);
}
function pvSyncScroll(){
  if(!pvEl)return;
  var b=pvEl.querySelector('.body'),t=pvEl.querySelector('.pvscroll i');
  if(!b||!t)return;
  var max=b.scrollHeight-b.clientHeight;
  if(max<=2){t.style.display='none';return;}
  t.style.display='block';
  var h=Math.max(24,Math.round(b.clientHeight*b.clientHeight/b.scrollHeight));
  var y=Math.round((b.scrollTop/max)*(b.clientHeight-h));
  t.style.height=h+'px';t.style.transform='translateY('+y+'px)';
}
function pvResetDel(){var b=document.getElementById('pvDel');if(b){b.disabled=false;b.innerHTML=PV_ICO_DEL;b.title='删除';}}
function pvClearImg(){
  var img=document.getElementById('pvImg');if(!img)return;
  /* 换 src 时浏览器会保留上一帧直到新图解码完成；大体积图尤其明显。
     先主动卸载旧图，删除/切图后立即消失，不会继续显示已删图片。 */
  img.onload=null;img.onerror=null;
  img.removeAttribute('src');
  img.style.opacity='0';
  img.onerror=function(){pvFail()};
  img.onload=function(){img.style.opacity='1';pvApplyRot();pvSyncScroll()};
}
function pvLoad(fresh){
  pvResetDel();
  var ib=document.getElementById('pvInfoBox');if(ib)ib.style.display='none';
  var img=document.getElementById('pvImg'),err=document.getElementById('pvErr');
  pvStage=0;err.style.display='none';img.style.display='';
  pvClearImg();
  pvSeq++;
  var seq=pvSeq;
  /* 预览按下载时间由近到远顺序浏览；复制链接始终是不带参数的随机接口 */
  var q='order=recent&i='+pvIdx+(pvEpoch?('&g='+pvEpoch):'');
  img.src=gwUrl(pvP)+'?'+q+(fresh?('&_='+Date.now()+'-'+seq):'');
  var n=document.getElementById('pvIdx');
  if(n){var shown=pvTotal?(pvIdx%pvTotal)+1:pvIdx+1;n.textContent=shown+'/'+(pvTotal||'?');}
  /* 左下角图片标识：采集图显示 wallhaven ID，自传图显示文件名前 6 位 */
  var d=document.getElementById('pvId');if(d)d.textContent='';
  if(pvLabelCtl)pvLabelCtl.abort();   /* 取消上一张未完成的标识请求，避免中间帧占用 */
  pvLabelCtl=(typeof AbortController!=='undefined')?new AbortController():null;
  var lopt=pvLabelCtl?{signal:pvLabelCtl.signal}:{};
  fetch(BASE+'/_preview_label?cat='+encodeURIComponent(pvP)+'&i='+pvIdx+'&_='+Date.now()+'-'+seq,lopt)
   .then(function(r){return r.json()}).then(function(j){
     if(seq!==pvSeq)return;                       /* 快速切图时只接受最后一次 */
     if(j&&typeof j.total==='number'&&j.total!==pvTotal){
       pvTotal=j.total;
       if(n)n.textContent=(pvTotal?(pvIdx%pvTotal)+1:pvIdx+1)+'/'+(pvTotal||'?');
     }
     var el=document.getElementById('pvId');
     if(el&&j&&j.ok)el.textContent=j.label||'';
     pvSyncBadges();
     if(j&&j.broken){var bb=document.getElementById('pvBadBox');if(bb)bb.style.display='flex';}
   }).catch(function(){});
  setTimeout(pvSyncScroll,0);
}
function pvFail(){
  var img=document.getElementById('pvImg'),err=document.getElementById('pvErr');
  if(pvStage===0){pvStage=1;img.src=directUrl(pvP)+'?order=recent&i='+pvIdx+(pvEpoch?('&g='+pvEpoch):'');return;}
  img.style.display='none';err.style.display='block';
  err.textContent='图片加载失败。请在与 NAS 同一网络的浏览器中打开这个直连地址：'+directUrl(pvP);
}
/* 切图节流：220ms 内多次翻页合并为最后一次加载，避免滑动中间帧请求 */
function pvScheduleLoad(){
  if(pvSwitchTimer){clearTimeout(pvSwitchTimer);pvSwitchTimer=null;}
  pvSwitchTimer=setTimeout(function(){pvSwitchTimer=null;pvLoad();},PV_SWITCH_MS);
}
function pvPrev(){if(pvBusy)return;pvIdx=Math.max(0,pvIdx-1);pvRotAnchor=-1;pvScheduleLoad();}
function pvNext(){if(pvBusy)return;pvIdx++;pvRotAnchor=-1;pvScheduleLoad();}
/* 自定义确认框：支持「不再提醒」勾选，避免 WebView 原生 confirm 无法带选项 */
function pvAsk(title,desc,showCheck,okText,onYes,danger){
  var box=document.getElementById('pvCfm');if(!box)return;
  var ct=document.getElementById('pvCfmt');
  ct.textContent=title;ct.style.color=danger?'#d92d20':'';
  document.getElementById('pvCfmd').textContent=desc;
  document.getElementById('pvCfmk').style.display=showCheck?'flex':'none';
  document.getElementById('pvCfmYes').textContent=okText||'确定';
  document.getElementById('pvCfmNo').textContent=showCheck?'取消':'关闭';
  if(showCheck)document.getElementById('pvNoRemind').checked=false;
  box.style.display='flex';
  document.getElementById('pvCfmNo').onclick=function(){box.style.display='none';};
  document.getElementById('pvCfmYes').onclick=function(){
    if(showCheck&&document.getElementById('pvNoRemind').checked){
      try{localStorage.setItem(PV_NOREMIND,'1')}catch(e){}
    }
    box.style.display='none';
    if(onYes)onYes();
  };
}
function pvShow(p,n){
  document.body.classList.add('pv-open');
  pvP=p;pvIdx=0;pvTotal=n||0;pvRotAnchor=-1;pvEpoch=0;
  if(!pvEl){
    pvEl=document.createElement('div');pvEl.id='pv';
    pvEl.innerHTML='<div class="card">'+
      '<div class="bwrap"><div class="body"><div class="frame"><img id="pvImg" alt="">'+
      '</div>'+
      '<div id="pvErr" class="err" style="display:none"></div></div>'+
      '<div class="pvscroll"><i></i></div>'+
      '<button id="pvX" type="button" title="关闭">'+PV_ICO_X+'</button>'+
      '<span id="pvTitle"></span><span id="pvId" class="pvcount"></span><span id="pvIdx" class="pvcount" title="点击跳转"></span></div>'+
      '<button id="pvNavPrev" class="pvn prev" type="button" title="上一张">'+PV_ICO_PREV+'</button>'+
      '<button id="pvNavNext" class="pvn next" type="button" title="下一张">'+PV_ICO_NEXT+'</button>'+
      '<div class="foot"><button id="pvMagic" type="button" title="魔术师">'+PV_ICO_MAGIC+'</button>'+
      '<button id="pvDel" class="danger" type="button" title="删除">'+PV_ICO_DEL+'</button>'+
      '<button id="pvRotCcw" type="button" title="逆时针旋转">'+PV_ICO_ROT_CCW+'</button>'+
      '<button id="pvRot" type="button" title="顺时针旋转">'+PV_ICO_ROT+'</button>'+
      '<button id="pvMove" type="button" title="移动到">'+PV_ICO_MOVE+'</button>'+
      '<button id="pvInfo" type="button" title="图片信息">'+PV_ICO_INFO+'</button>'+
      '<button id="pvSaveRot" type="button" title="保存方向" style="display:none">'+PV_ICO_SAVE+'</button>'+
      '<button id="pvFull" type="button" title="全屏">'+PV_ICO_FS+'</button></div>'+
      '<div id="pvCfm" class="cfm" style="display:none"><div class="cfmcard">'+
      '<div class="cfmt" id="pvCfmt"></div><div class="cfmd" id="pvCfmd"></div>'+
      '<label class="cfmk" id="pvCfmk"><input type="checkbox" id="pvNoRemind">不再提醒</label>'+
      '<div class="cfmact"><button id="pvCfmNo" type="button">取消</button>'+
      '<button id="pvCfmYes" class="danger" type="button">删除</button></div></div></div>'+
      '<div id="pvJumpBox" class="cfm" style="display:none"><div class="cfmcard">'+
'<div class="cfmt">跳转到第几张</div>'+
'<div class="cfmd" id="pvJumpHint"></div>'+
'<input id="pvJumpIn" class="jnum" type="number" inputmode="numeric" min="1" step="1" placeholder="输入序号">'+
'<div class="cfmact"><button id="pvJumpNo" type="button">取消</button>'+
'<button id="pvJumpYes" type="button">跳转</button></div></div></div>'+
'<div id="pvMoveBox" class="cfm" style="display:none"><div class="cfmcard">'+
      '<div class="cfmt">移动到其他分类</div>'+
      '<div class="mv-sel tset" id="pvMoveSel" data-v=""><div class="tcur" id="pvMoveSelCur">选择目标分类</div>'+
      '<div class="topts" id="pvMoveSelOpts"></div></div>'+
      '<div class="cfmact"><button id="pvMoveNo" type="button">取消</button>'+
      '<button id="pvMoveYes" type="button">移动</button></div></div></div></div>'+
'<div id="pvInfoBox" class="cfm" style="display:none"><div class="cfmcard">'+
      '<div class="cfmd" id="pvInfoBody"></div>'+
      '</div></div>'+
'<div id="pvBadBox" class="cfm" style="display:none"><div class="cfmcard">'+
      '<div class="cfmt">图片已损坏</div>'+
      '<div class="cfmd" id="pvBadd">图片数据不完整，建议删除它和下载记录重新采集。</div>'+
      '<div class="cfmact"><button id="pvBadRe" type="button"><span class="bt-full">立即重新采集</span><span class="bt-mini">立即重采</span></button>'+
      '<button id="pvBadDel" class="danger" type="button"><span class="bt-full">删除图片和记录</span><span class="bt-mini">清除数据</span></button>'+
      '<button id="pvBadNo" type="button"><span class="bt-full">稍后处理</span><span class="bt-mini">稍后处理</span></button></div></div></div>';
    document.body.appendChild(pvEl);
    pvEl.addEventListener('click',function(e){if(e.target===pvEl)pvClose()});
    document.getElementById('pvX').onclick=function(e){e.stopPropagation();pvClose();};
    document.getElementById('pvFull').onclick=pvFullToggle;
    document.getElementById('pvNavPrev').onclick=function(e){e.stopPropagation();pvPrev();};
    document.getElementById('pvNavNext').onclick=function(e){e.stopPropagation();pvNext();};
    document.getElementById('pvDel').onclick=function(){pvDelete()};
    document.getElementById('pvMagic').onclick=function(){pvMagic()};
    document.getElementById('pvRotCcw').onclick=function(){pvRotate(270)};
    document.getElementById('pvRot').onclick=function(){pvRotate(90)};
    document.getElementById('pvSaveRot').onclick=function(){pvSaveRot()};
    document.getElementById('pvMove').onclick=function(){pvMoveOpen()};
    document.getElementById('pvInfo').onclick=function(e){e.stopPropagation();pvInfoOpen()};
    document.getElementById('pvInfoBox').onclick=function(){if(Date.now()-pvInfoShownAt>350)this.style.display='none';};
    document.getElementById('pvBadNo').onclick=function(){document.getElementById('pvBadBox').style.display='none';};
    document.getElementById('pvBadDel').onclick=function(){pvBadDelete()};
    document.getElementById('pvBadRe').onclick=function(){pvBadRecollect()};
    /* 浮层是全屏覆盖层（z-index:10），会拦截图片区触摸；下滑关闭必须绑在浮层自身。
       旋转态浮层不跟着转，按屏幕坐标判定即可；阈值比图片区略宽松。 */
    var pvInfoBoxEl=document.getElementById('pvInfoBox'),ibTsX=0,ibTsY=0;
    pvInfoBoxEl.addEventListener('touchstart',function(e){
      if(e.touches.length===1){ibTsX=e.touches[0].clientX;ibTsY=e.touches[0].clientY;}
    },{passive:true});
    pvInfoBoxEl.addEventListener('touchend',function(e){
      if(!e.changedTouches||e.changedTouches.length!==1)return;
      var dx=e.changedTouches[0].clientX-ibTsX,dy=e.changedTouches[0].clientY-ibTsY;
      /* 浮层关闭：左转/右转各一套（飞牛读不到屏幕方向，不用共用换算） */
      var adx=Math.abs(dx),ady=Math.abs(dy),close=false;
      if(pvRot===90){close=(dx<-40&&adx>=ady*0.8);}       /* 右转：实际左滑=视觉下滑 */
      else if(pvRot===270){close=(dx>40&&adx>=ady*0.8);}  /* 左转：实际右滑=视觉下滑 */
      else{close=(dy>40&&ady>=adx*0.8);}                  /* 未转：实际下滑 */
      if(close){this.style.display='none';pvLastTapT=0;}
    },{passive:true});
    document.getElementById('pvIdx').onclick=function(e){e.stopPropagation();pvJumpOpen();};
    document.getElementById('pvJumpNo').onclick=function(){document.getElementById('pvJumpBox').style.display='none';};
    document.getElementById('pvJumpYes').onclick=function(){pvJumpDo();};
    document.getElementById('pvJumpIn').onkeydown=function(e){if(e.key==='Enter'){e.preventDefault();pvJumpDo();}};
    document.getElementById('pvMoveNo').onclick=function(){document.getElementById('pvMoveBox').style.display='none'};
    document.getElementById('pvMoveYes').onclick=function(){pvMoveDo()};
    document.getElementById('pvMoveSelCur').onclick=function(e){e.stopPropagation();document.getElementById('pvMoveSel').classList.toggle('open');};
    document.addEventListener('click',function(){document.getElementById('pvMoveSel').classList.remove('open');});
    document.getElementById('pvImg').onerror=function(){pvFail()};
    /* 手机端手势：左滑下一张、右滑上一张；旋转后方向随卡片一起转 */
    var bEl=pvEl.querySelector('.body'),tsX=0,tsY=0;
    bEl.addEventListener('scroll',function(){pvSyncScroll();pvSyncBadges();});
    document.getElementById('pvImg').onload=function(){pvApplyRot();pvSyncScroll()};
    window.addEventListener('resize',function(){pvApplyRot();pvSyncScroll()});
    bEl.addEventListener('touchstart',function(e){
      if(e.touches.length===1){tsX=e.touches[0].clientX;tsY=e.touches[0].clientY;}
    },{passive:true});
    var pvLastTapT=0,pvLastTapX=0,pvLastTapY=0;
    bEl.addEventListener('touchend',function(e){
      if(!e.changedTouches||e.changedTouches.length!==1)return;
      var tx=e.changedTouches[0].clientX,ty=e.changedTouches[0].clientY;
      var dx=tx-tsX,dy=ty-tsY;
      var ib=document.getElementById('pvInfoBox'),ibOn=ib&&ib.style.display==='flex';
      var adx=Math.abs(dx),ady=Math.abs(dy);
      /* 飞牛 WebView 读不到屏幕实际方向：左转与右转各写死一套，绝不共用换算。
         切图先判（纵向 dy 主导），信息卡片后判（横向 dx 主导），带斜向也能识别。 */
      if(pvRot===90){
        /* 右转90：视觉左滑=实际上滑(dy<0)→下一张；视觉右滑=实际下滑(dy>0)→上一张
                   视觉上滑=实际右滑(dx>0)→弹卡片；视觉下滑=实际左滑(dx<0)→关卡片 */
        if(ady>=45&&ady>=adx*0.8){pvLastTapT=0;if(dy<0)pvNext();else pvPrev();return;}
        if(adx>=50){pvLastTapT=0;if(dx>0)pvInfoOpen();else if(ibOn)ib.style.display='none';return;}
      }else if(pvRot===270){
        /* 左转270：视觉左滑=实际下滑(dy>0)→下一张；视觉右滑=实际上滑(dy<0)→上一张
                    视觉上滑=实际左滑(dx<0)→弹卡片；视觉下滑=实际右滑(dx>0)→关卡片 */
        if(ady>=45&&ady>=adx*0.8){pvLastTapT=0;if(dy>0)pvNext();else pvPrev();return;}
        if(adx>=50){pvLastTapT=0;if(dx<0)pvInfoOpen();else if(ibOn)ib.style.display='none';return;}
      }else{
        /* 未旋转：左右滑切图、上滑弹卡片、下滑关卡片 */
        if(adx>=45&&adx>=ady*0.8){pvLastTapT=0;if(dx<0)pvNext();else pvPrev();return;}
        if(ady>=50){pvLastTapT=0;if(dy<0)pvInfoOpen();else if(ibOn)ib.style.display='none';return;}
      }
      /* 未达到滑动阈值：点击关闭卡片、双击切换悬浮元素 */
      var now=Date.now();
      if(ibOn&&now-pvInfoShownAt>350){ib.style.display='none';pvLastTapT=0;return;}
      if(now-pvLastTapT<600&&Math.abs(tx-pvLastTapX)<40&&Math.abs(ty-pvLastTapY)<40){
        pvLastTapT=0;
        ['pvCfm','pvJumpBox','pvMoveBox','pvInfoBox'].forEach(function(id){
          var el=document.getElementById(id);if(el)el.style.display='none';
        });
        pvEl.classList.toggle('quiet');
        setTimeout(function(){pvSyncScroll();pvSyncBadges();},0);
      }else{pvLastTapT=now;pvLastTapX=tx;pvLastTapY=ty;}
    },{passive:true});
    /* 电脑端看图：图片区左 1/3 上一张、右 1/3 下一张；中间 1/3 单击显示/隐藏悬浮元素。
       全屏与窗口预览都按图片实际绘制区分三段（窗口卡片较窄，若按视口分会导致点图片左右不切图）；底栏始终保留。 */
    bEl.addEventListener('click',function(e){
      if(!pvEl)return;
      if(!window.matchMedia||!window.matchMedia('(hover:hover) and (pointer:fine)').matches)return;
      var cfm=document.getElementById('pvCfm');if(cfm&&cfm.style.display==='flex')return;
      var desktop=window.matchMedia&&window.matchMedia('(min-width:901px)').matches;
      var lo=0,hi=window.innerWidth;
      var ir=document.getElementById('pvImg').getBoundingClientRect();
      if(ir.width>60){lo=ir.left;hi=ir.right;}  /* 按图片绘制区分三段，居中留白也一致 */
      var rel=(e.clientX-lo)/(hi-lo);
      if(rel<1/3){pvPrev();return;}
      if(rel>2/3){pvNext();return;}
      if(!desktop)return;  /* 仅电脑端中间段切换悬浮元素，手机端不响应 */
      ['pvCfm','pvJumpBox','pvMoveBox','pvInfoBox'].forEach(function(id){
        var el=document.getElementById(id);if(el)el.style.display='none';
      });
      pvEl.classList.toggle('quiet');
      setTimeout(function(){pvSyncScroll();pvSyncBadges();},0);
    });
    /* 电脑端看图：键盘左右方向键切图（左=上一张，右=下一张），全屏与非全屏均可。
       挂在 document 上一次即可；预览关闭时 pvEl 为 null 直接返回；确认框弹出或输入框聚焦时不抢键。 */
    document.addEventListener('keydown',function(e){
      if(!pvEl||!pvEl.parentNode)return;
      if(e.key!=='ArrowLeft'&&e.key!=='ArrowRight')return;
      if(!window.matchMedia||!window.matchMedia('(hover:hover) and (pointer:fine)').matches)return;
      var cfm=document.getElementById('pvCfm');if(cfm&&cfm.style.display==='flex')return;
      var tag=(e.target&&e.target.tagName||'').toLowerCase();
      if(tag==='input'||tag==='textarea'||tag==='select')return;
      e.preventDefault();
      if(e.key==='ArrowLeft')pvPrev();else pvNext();
    });
  }
  /* 手机端直接进全屏预览；电脑端仍用窗口预览 */
  var wantFull=window.matchMedia&&window.matchMedia('(max-width:900px)').matches;
  if(wantFull!==pvEl.classList.contains('full'))pvFullToggle();
  document.getElementById('pvTitle').textContent='最近下载';
  pvLoad();
}
function pvDelete(){
  var btn=document.getElementById('pvDel');if(!btn||btn.disabled)return;
  var go=function(){
    btn.disabled=true;
    pvBusy=true;
    if(pvSwitchTimer){clearTimeout(pvSwitchTimer);pvSwitchTimer=null;}
    pvClearImg();   /* 请求发出即清旧画面，不等后端扫描删副本 */
    fetch(BASE+'/_image/delete',{method:'POST',
      headers:{'Content-Type':'application/x-www-form-urlencoded'},
      body:'cat='+encodeURIComponent(pvP)+'&i='+pvIdx})
     .then(function(r){return r.json()}).then(function(j){
       pvBusy=false;
       if(!j.ok){btn.disabled=false;btn.title='删除失败，可重试';msg('删除失败：'+(j.error||'未知错误'),'warn');pvLoad();return;}
       /* 只删当前这张时不展示任何多余状态，直接切下一张；
          发生跨目录联动时给一次性提示，并修正当前接口可能被连带删掉的数量。 */
       /* 后端按删除后的真实列表给出下一张位置与总数，不再本地猜测 */
       if(typeof j.total==='number')pvTotal=j.total;
       else if(pvTotal>0)pvTotal=Math.max(0,pvTotal-1-(j.synced_cat||0));
       if(typeof j.new_index==='number')pvIdx=j.new_index;
       pvEpoch++;   /* 世代偏移：后续「上一张」不再命中删前缓存的旧图 */
       pvRotAnchor=-1;
       if(j.synced)msg('已同步清理 '+j.synced+' 张相同图片'+(j.synced_failed?('，'+j.synced_failed+' 张失败'):''));
       pvLoad(true);   /* 删除这一次带时间戳，确保立刻换掉旧图 */
     }).catch(function(e){pvBusy=false;btn.disabled=false;btn.title='删除失败，可重试';msg('请求失败：'+e,'warn');pvLoad();});
  };
  var silent=false;try{silent=localStorage.getItem(PV_NOREMIND)==='1'}catch(e){}
  if(silent){go();return;}
  var tip=CLEANUP_UPLOADS
    ? '采集图会加入黑名单；自传图按内容指纹记录墓碑。其他目录里的同一张图会一起删除。'
    : '加入全局黑名单，其他目录里的同一张采集图也会一起删除，以后采集任务扫到自动跳过。自传图只删当前这一张。';
  pvAsk('删除这张图片？',tip,true,'删除',go);
}
/* 坏图提示的两个操作：删除图片和记录 / 立即重新采集 */
function pvBadHide(){var b=document.getElementById('pvBadBox');if(b)b.style.display='none';}
function pvBadRecollect(){
  pvBadHide();
  var btn=document.getElementById('pvBadRe');
  if(btn){btn.disabled=true;btn.innerHTML='<span class="bt-full">采集中，请稍候…</span><span class="bt-mini">采集中…</span>';}
  msg('正在重新采集，请稍候…');
  fetch(BASE+'/_image/recollect',{method:'POST',
    headers:{'Content-Type':'application/x-www-form-urlencoded'},
    body:'cat='+encodeURIComponent(pvP)+'&i='+pvIdx})
   .then(function(r){return r.json()}).then(function(j){
     if(btn){btn.disabled=false;btn.innerHTML='<span class="bt-full">立即重新采集</span><span class="bt-mini">立即重采</span>';}
     if(!j.ok){pvAsk('重新采集失败',j.error||'未知错误',false,'知道了',null,true);return;}
     msg('已重新采集 '+j.name+'（'+Math.round(j.size/1024)+' KB）');
     pvIdx=j.new_index||0;pvTotal=j.total||pvTotal;
     pvEpoch++;pvRotAnchor=-1;pvLoad(true);
   }).catch(function(e){
     if(btn){btn.disabled=false;btn.innerHTML='<span class="bt-full">立即重新采集</span><span class="bt-mini">立即重采</span>';}
     pvAsk('重新采集失败',String(e),false,'知道了',null,true);
   });
}
function pvBadDelete(){
  pvBadHide();
  fetch(BASE+'/_image/delete_broken',{method:'POST',
    headers:{'Content-Type':'application/x-www-form-urlencoded'},
    body:'cat='+encodeURIComponent(pvP)+'&i='+pvIdx})
   .then(function(r){return r.json()}).then(function(j){
     if(!j.ok){pvAsk('删除失败',j.error||'未知错误',false,'知道了',null,true);return;}
     if(pvTotal>0)pvTotal=Math.max(0,pvTotal-1);
     pvIdx=j.new_index||0;pvEpoch++;pvRotAnchor=-1;pvLoad(true);
   }).catch(function(e){pvAsk('删除失败',String(e),false,'知道了',null,true)});
}
/* 深度扫描后台进度：每 2 秒轮询，直到拿到结果或超时兜底 */
function rpDeepPoll(cb){
  var n=0;
  var tick=function(){
    fetch(BASE+'/_deep_scan/status',{cache:'no-store'})
     .then(function(r){return r.json()}).then(function(s){
       if(!s.ok||!s.running||s.result||++n>900){cb(s||{});return;}
       setTimeout(tick,2000);
     }).catch(function(){if(++n>900){cb({});return;}setTimeout(tick,3000)});
  };
  tick();
}
function rpDeepText(j,res){
  var d=(res&&res.result)||{};
  var s='补拉黑：新拉黑 '+(j.added||0)+' 个 ID（黑名单共 '+(j.total||0)+' 个）；\\n'
       +'全局清理：删除 '+(j.removed||0)+' 张；\\n';
  if(!d.ok)s+='深度扫描失败：'+((d&&d.error)||'未知错误');
  else s+='坏图清理：删除 '+(d.bad_removed||0)+' 张、清记录 '+(d.bad_records||0)
          +' 条（共扫描 '+(d.bad_scanned||0)+' 张）。\\n同步清理失效下载记录 '
          +((j.records_removed||0)+(d.bad_records||0))+' 条。';
  return s;
}
/* 魔术师：① 把「imageid.list.txt 有记录但文件已被外部删除」的 ID 补入黑名单；
   ② 全局删除所有分类和备份目录里 ID 已进黑名单的采集图（自传图无 ID，不会被删） */
function pvMagic(){
  var btn=document.getElementById('pvMagic');if(!btn||btn.disabled)return;
  var tip=CLEANUP_UPLOADS
    ? '采集图会加入黑名单；自传图按内容指纹记录墓碑。副本会一起删除。'
    : '加入全局黑名单，其他副本也会一起删除。自传图只删当前这一张。';
  var normalDesc='① 补齐缺失的图片索引（有图无记录）；\\n② 补录全局黑名单并清理失效下载记录；\\n③ 全局清理已进黑名单的图片；\\n④ '
    +(DEEP_SCAN_ENABLED?'深度检测并清理损坏图片（逐张解码，后台执行）':'按容器尾标记清理损坏的图片和下载记录')
    +(CLEANUP_UPLOADS?'；\\n⑤ 按内容指纹清理删除过的自传图副本。':'。\\n自传图不会被删除。');
  var run=function(){
    var old=btn.title||'魔术师';btn.disabled=true;btn.title='处理中…';
    fetch(BASE+'/_image/magician',{method:'POST',
      headers:{'Content-Type':'application/x-www-form-urlencoded'},
      body:'cat='+encodeURIComponent(pvP)})
     .then(function(r){return r.json()}).then(function(j){
       btn.disabled=false;btn.title=old;
       if(!j.ok){pvAsk('魔术师失败',j.error||'未知错误',false,'知道了',null);return;}
       if(j.deep_pending){
         pvAsk('魔术师 · 深度扫描已启动',
           '索引补齐、补拉黑、全局清理已完成。坏图检测正在后台逐张进行，可继续使用页面，完成后会提示结果。',
           false,'知道了',function(){rpDeepPoll(function(s){
             pvAsk('魔术师完成（深度扫描）',rpDeepText(j,s),false,'知道了',function(){pvEpoch++;pvLoad(true)});
           })});
         return;
       }
       if(j.deep_busy){
         pvAsk('魔术师', '已有深度扫描在后台运行，请等它结束后再试。',false,'知道了',null);return;
       }
       /* 当前接口图片被删后重新取总数、回到第一张，避免数字错位 */
       pvTotal=j.remaining;pvIdx=0;
       pvAsk('魔术师完成',
         '补齐索引：新增 '+(j.records_added||0)+' 条记录；\\n补拉黑：新拉黑 '+j.added+' 个 ID（黑名单共 '+j.total+' 个）；\\n全局清理：共删除 '+j.removed+' 张（采集图 '+j.collected_removed+' / 自传图 '+j.upload_removed+'；当前接口 '+j.in_category+' 张，备份目录 '+j.in_backup+' 张）；\\n坏图清理：删除 '+(j.bad_removed||0)+' 张、清记录 '+(j.bad_records||0)+' 条；\\n同步清理失效下载记录 '+j.records_removed+' 条。',
         false,'知道了',function(){pvEpoch++;pvLoad(true)});
     }).catch(function(e){btn.disabled=false;btn.title=old;pvAsk('魔术师失败',String(e),false,'知道了',null)});
  };
  var ask=function(est,deepEst){
    if(DEEP_SCAN_ENABLED)normalDesc+='\\n预估全库深度扫描约 '+deepEst+' 秒，后台执行，可中途离开页面。';
    if(est>=50){
      pvAsk('大批量清理 · 请确认',
        '本次预计清理约 '+est+' 张图片（已拉黑的副本 + 已损坏图），删除后不可恢复。\\n'+tip,
        false,'确认清理 '+est+' 张',run,true);
    }else{
      pvAsk('魔术师 · 批量拉黑并清理',normalDesc,false,'开始',run);
    }
  };
  /* 先只读预估清理量，量大时升级为红色警告；统计失败仍按普通确认执行，不阻断功能 */
  fetch(BASE+'/_consistency',{cache:'no-store'})
    .then(function(r){return r.json()})
    .then(function(j){ask((j.in_blacklist_with_file||0)+(j.backup_blacklist_hits||0)+(j.broken_images||0),j.deep_est||0)})
    .catch(function(){ask(0,0)});
}
/* 聚合接口拖动排序：抓起悬浮跟随手指，其余行 FLIP 平滑让位，松手回弹落位 */
(function(){
  var box=document.querySelector('#panel-api .autoapis .apis');
  if(!box)return;
  var dragging=null,gap=null,startY=0,moved=false,lastBefore,lastTop=0;
  function rows(){return [].slice.call(box.querySelectorAll('.api.ca-api'));}
  function clientY(e){return (e.touches&&e.touches.length?e.touches[0].clientY:(e.changedTouches&&e.changedTouches.length?e.changedTouches[0].clientY:e.clientY));}
  function buzz(ms){try{if(navigator.vibrate)navigator.vibrate(ms);}catch(_e){}}
  /* 占位槽换位时，让其余行做 FLIP 动画：先瞬移到旧位置，再平滑归位 */
  function flipMove(){
    var els=rows().filter(function(r){return r!==dragging;});
    var old=[];
    for(var i=0;i<els.length;i++)old.push(els[i].getBoundingClientRect().top);
    if(lastBefore)box.insertBefore(gap,lastBefore);else box.appendChild(gap);
    for(var i=0;i<els.length;i++){
      var d=old[i]-els[i].getBoundingClientRect().top;
      if(!d)continue;
      els[i].style.transition='none';
      els[i].style.transform='translateY('+d+'px)';
      void els[i].offsetHeight;
      els[i].style.transition='';
      els[i].style.transform='';
    }
  }
  function begin(e){
    if(dragging)return;
    if(e.type==='mousedown'&&e.button!==0)return;
    var h=e.target;
    while(h&&h!==box&&!(h.classList&&h.classList.contains('ca-drag')))h=h.parentNode;
    if(!h||h===box)return;
    var row=h.parentNode;
    if(!row||!row.classList.contains('ca-api'))return;
    e.preventDefault();
    dragging=row;startY=clientY(e);moved=false;lastBefore=undefined;
    var r=row.getBoundingClientRect(),br=box.getBoundingClientRect();
    gap=document.createElement('div');
    gap.className='api ca-api ca-gap';
    gap.style.height=r.height+'px';
    box.insertBefore(gap,row);
    box.classList.add('ca-anim');
    row.classList.add('ca-lift');
    /* 拖起行改为绝对定位悬浮，脱离文档流，占位槽负责留出空隙 */
    row.style.width=r.width+'px';
    row.style.position='absolute';
    row.style.left=(r.left-br.left)+'px';
    row.style.top=(r.top-br.top)+'px';
    lastTop=r.top;
    buzz(10);
  }
  function move(e){
    if(!dragging)return;
    e.preventDefault();
    var y=clientY(e);
    if(Math.abs(y-startY)>4)moved=true;
    dragging.style.transform='translateY('+(y-lastTop)+'px)';
    var targets=rows().filter(function(r){return r!==dragging&&r!==gap;});
    var before=null;
    for(var i=0;i<targets.length;i++){
      var b=targets[i].getBoundingClientRect();
      if(y<b.top+b.height/2){before=targets[i];break;}
    }
    if(before!==lastBefore){
      lastBefore=before;
      if(moved){flipMove();buzz(6);}
    }
  }
  function end(e){
    if(!dragging)return;
    if(e.cancelable)e.preventDefault();
    var row=dragging;
    dragging=null;
    var vr=row.getBoundingClientRect();
    row.style.transition='none';
    row.classList.remove('ca-lift');
    row.style.position='';row.style.left='';row.style.top='';row.style.width='';
    row.style.transform='';
    if(gap&&gap.parentNode)box.insertBefore(row,gap);
    if(gap&&gap.parentNode)gap.parentNode.removeChild(gap);
    gap=null;lastBefore=undefined;
    /* 从松手时的视觉位置平滑落回最终槽位 */
    var nr=row.getBoundingClientRect();
    var d=vr.top-nr.top;
    void row.offsetHeight;
    if(Math.abs(d)>1){
      row.style.transition='transform .2s ease, box-shadow .2s ease';
      row.style.transform='translateY('+d+'px)';
      void row.offsetHeight;
      row.style.transform='';
    }
    box.classList.remove('ca-anim');
    setTimeout(function(){row.style.transition='';row.style.transform='';},240);
    if(!moved)return;
    var order=rows().map(function(r){return r.getAttribute('data-ca')||''}).filter(Boolean);
    if(!order.length)return;
    fetch(BASE+'/_custom_apis/reorder',{method:'POST',
      headers:{'Content-Type':'application/x-www-form-urlencoded'},
      body:'name='+order.map(encodeURIComponent).join('&name=')})
     .then(function(r){return r.json()}).then(function(j){
       if(!j||!j.ok)msg('排序保存失败：'+((j&&j.error)||'未知错误'),'warn');
     }).catch(function(err){msg('排序保存失败：'+err,'warn')});
  }
  box.addEventListener('touchstart',begin,{passive:false});
  box.addEventListener('touchmove',move,{passive:false});
  box.addEventListener('touchend',end,{passive:false});
  box.addEventListener('touchcancel',end,{passive:false});
  box.addEventListener('mousedown',begin);
  document.addEventListener('mousemove',move);
  document.addEventListener('mouseup',end);
})();

/* 单文件夹接口：就地编辑推送频率 */
var AE_EDITOR_HOME=null,AE_EDITOR_HOME_NEXT=null,AE_OLD='';
function aeEditorHome(){
  var ed=document.getElementById('aeEditor');
  if(!AE_EDITOR_HOME&&ed&&ed.parentNode){AE_EDITOR_HOME=ed.parentNode;AE_EDITOR_HOME_NEXT=ed.nextSibling;}
}
function aeEditorPlace(row){
  var ed=document.getElementById('aeEditor');if(!ed)return;
  aeEditorHome();
  if(row&&row.parentNode)row.parentNode.insertBefore(ed,row.nextSibling);
  else if(AE_EDITOR_HOME){
    if(AE_EDITOR_HOME_NEXT&&AE_EDITOR_HOME_NEXT.parentNode===AE_EDITOR_HOME)
      AE_EDITOR_HOME.insertBefore(ed,AE_EDITOR_HOME_NEXT);
    else AE_EDITOR_HOME.appendChild(ed);
  }
}
function aeMsg(t,c){var e=document.getElementById('aeMsg');if(e){e.textContent=t;e.className=t?'cfgmsg show '+(c||''):'cfgmsg';}}
function aeOpenEdit(name,interval,row){
  aeEditorPlace(row);
  document.getElementById('aeName').value=name||'';
  document.getElementById('aePush').value=interval||'00:00:00';
  AE_OLD=name||'';
  document.getElementById('aeEditor').style.display='flex';
  aeMsg('','');
}
document.getElementById('aeCancel').onclick=function(){aeEditorPlace(null);document.getElementById('aeEditor').style.display='none';aeMsg('','')};
document.getElementById('aeSave').onclick=function(){
  var btn=this,name=AE_OLD,v=document.getElementById('aePush').value.trim();
  btn.disabled=true;aeMsg('正在保存…','');
  fetch(BASE+'/_push_intervals',{method:'POST',
    headers:{'Content-Type':'application/x-www-form-urlencoded'},
    body:'auto:'+encodeURIComponent(name)+'='+encodeURIComponent(v)})
   .then(function(r){return r.json()}).then(function(j){
     btn.disabled=false;
     if(!j.ok){aeMsg('保存失败：'+(j.error||'未知错误'),'warn');return;}
     location.reload();
   }).catch(function(e){btn.disabled=false;aeMsg('请求失败：'+e,'warn')});
};
/* 自定义接口管理：新建/编辑/删除多个文件夹聚合接口 */
var CA_CATS=[],CA_EDIT_OLD='',CA_EDITOR_HOME=null,CA_EDITOR_HOME_NEXT=null;
function caEditorHome(){
  var ed=document.getElementById('caEditor');
  if(!CA_EDITOR_HOME&&ed&&ed.parentNode){CA_EDITOR_HOME=ed.parentNode;CA_EDITOR_HOME_NEXT=ed.nextSibling;}
}
function caEditorPlace(row){
  var ed=document.getElementById('caEditor');if(!ed)return;
  caEditorHome();
  if(row&&row.parentNode)row.parentNode.insertBefore(ed,row.nextSibling);
  else if(CA_EDITOR_HOME){
    if(CA_EDITOR_HOME_NEXT&&CA_EDITOR_HOME_NEXT.parentNode===CA_EDITOR_HOME)
      CA_EDITOR_HOME.insertBefore(ed,CA_EDITOR_HOME_NEXT);
    else CA_EDITOR_HOME.appendChild(ed);
  }
}
function caMsg(t,c){var e=document.getElementById('caMsg');if(e){e.textContent=t;e.className=t?'cfgmsg show '+(c||''):'cfgmsg';}}
function caLoadCats(cb){
  fetch(BASE+'/_custom_apis',{cache:'no-store'})
   .then(function(r){return r.json()}).then(function(j){
     if(!j.ok){caMsg('读取文件夹列表失败','warn');return;}
     CA_CATS=j.categories||[];cb();
   }).catch(function(e){caMsg('读取失败：'+e,'warn')});
}
function caOpenEdit(name,folders,tags,row,push){
  caLoadCats(function(){
    caEditorPlace(row);
    var box=document.getElementById('caFolders');
    box.innerHTML=(CA_CATS.length?CA_CATS.map(function(n){
      var on=(folders||[]).indexOf(n)>=0;
      return '<label class="ca-folder"><input type="checkbox" value="'+n+'"'+(on?' checked':'')+'>'+n+'</label>';
    }).join(''):'<span class="kv">图库里还没有文件夹</span>');
    document.getElementById('caName').value=name||'';
    document.getElementById('caTags').value=tags||'';
    document.getElementById('caPush').value=push||'00:00:00';
    CA_EDIT_OLD=name||'';
    document.getElementById('caEditor').style.display='flex';
    caMsg('','');
    document.getElementById('caName').focus();
  });
}
document.getElementById('caNew').onclick=function(e){e.preventDefault();e.stopPropagation();var d=this.closest('details');if(d)d.open=true;caOpenEdit('',[],null,null,'00:00:00');};
document.getElementById('caCancel').onclick=function(){caEditorPlace(null);document.getElementById('caEditor').style.display='none';caMsg('','')};
document.getElementById('caSave').onclick=function(){
  var btn=this,name=document.getElementById('caName').value.trim();
  if(!name){caMsg('请填写接口名','warn');return;}
  var picked=[];
  [].forEach.call(document.querySelectorAll('#caFolders input:checked'),function(x){picked.push(x.value)});
  if(picked.length<2){caMsg('请至少选择两个文件夹','warn');return;}
  btn.disabled=true;caMsg('正在保存…','');
  var body='name='+encodeURIComponent(name)+'&old='+encodeURIComponent(CA_EDIT_OLD)
    +'&tags='+encodeURIComponent(document.getElementById('caTags').value.trim())
    +'&push_interval='+encodeURIComponent(document.getElementById('caPush').value.trim())
    +picked.map(function(f){return '&folders='+encodeURIComponent(f)}).join('');
  fetch(BASE+'/_custom_apis/save',{method:'POST',
    headers:{'Content-Type':'application/x-www-form-urlencoded'},body:body})
   .then(function(r){return r.json()}).then(function(j){
     btn.disabled=false;
     if(!j.ok){caMsg('保存失败：'+(j.error||'未知错误'),'warn');return;}
     location.reload();
   }).catch(function(e){btn.disabled=false;caMsg('请求失败：'+e,'warn')});
};
function caDel(name){
  if(!window.mfAsk){window.location.reload();return;}
  window.mfAsk('删除自定义接口','确定删除「'+name+'」吗？\\n只删除这个聚合接口，不会删除任何文件夹和图片。',
    '确认删除',function(){
      fetch(BASE+'/_custom_apis/delete',{method:'POST',
        headers:{'Content-Type':'application/x-www-form-urlencoded'},
        body:'name='+encodeURIComponent(name)})
       .then(function(r){return r.json()}).then(function(j){
         if(!j.ok){window.mfAsk('删除失败',j.error||'未知错误','知道了',null);return;}
         location.reload();
       }).catch(function(e){window.mfAsk('删除失败',String(e),'知道了',null)});
    },true);
}
/* Copy buttons: delegated binding + clipboard API -> execCommand -> selectable box.
   The fnOS App embeds this page in an iframe where clipboard-write is often
   denied, so a silent Promise rejection must never leave the button dead. */
function cpToast(msg){
  if(!window.matchMedia||!matchMedia('(max-width:900px)').matches)return;
  var t=document.getElementById('cpToast');
  if(!t){t=document.createElement('div');t.id='cpToast';t.className='cp-toast';document.body.appendChild(t);}
  t.textContent=msg;t.classList.add('on');
  clearTimeout(t._tm);t._tm=setTimeout(function(){t.classList.remove('on')},1500);
}
function copyUrl(btn){
  /* Copy the token-free, host-aware URL (see directUrl above). */
  var url=directUrl(btn.getAttribute('data-p')||'');
  if(btn.getAttribute('data-seq')){
    /* 每次复制生成一个专属 token，各设备/轮播实例用各自地址、计数互不影响 */
    var tk='tok'+Date.now().toString(36)+Math.random().toString(36).slice(2,10);
    url+='?order=seq&t='+tk;
  }
  var tx=btn.querySelector('.at'),old=tx?tx.textContent:(btn.textContent||'随机图 API');
  btn.style.minWidth=btn.offsetWidth+'px'; /* lock width so the border won't shrink on short labels */
  function done(){
    if(tx)tx.textContent='已复制';else btn.textContent='已复制';
    btn.classList.add('copied');
    cpToast('链接已复制');
    setTimeout(function(){if(tx)tx.textContent=old;else btn.textContent=old;btn.classList.remove('copied')},1600);
  }
  function legacy(){
    var ta=document.createElement('textarea');
    ta.value=url;ta.setAttribute('readonly','');
    ta.style.cssText='position:fixed;left:-9999px;top:0;opacity:0';
    document.body.appendChild(ta);ta.focus();ta.select();
    ta.setSelectionRange(0,url.length);
    var ok=false;try{ok=document.execCommand('copy')}catch(e){}
    document.body.removeChild(ta);return ok;
  }
  function manual(){
    var act=btn.parentNode,box=act.querySelector('.cpbox');
    if(!box){
      box=document.createElement('input');box.className='cpbox';box.type='text';
      box.readOnly=true;box.value=url;
      box.style.cssText='width:100%;min-width:0;border:1px solid #d5d9de;border-radius:6px;padding:6px 8px;font:12px monospace;color:#1f2328';
      act.appendChild(box);
    }
    box.style.display='block';box.focus();box.select();
    if(tx)tx.textContent='长按上方地址复制';else btn.textContent='长按上方地址复制';
    setTimeout(function(){if(tx)tx.textContent=old;else btn.textContent=old},5000);
  }
  function fallback(){if(legacy()){done()}else{manual()}}
  if(navigator.clipboard&&navigator.clipboard.writeText){
    try{navigator.clipboard.writeText(url).then(done,fallback)}catch(e){fallback()}
  }else{fallback()}
}
document.addEventListener('click',function(e){
  var b=e.target;
  while(b&&b!==document){
    if(b.getAttribute){
      var p=b.getAttribute('data-p');
      var cls=' '+(b.className||'')+' ';
      if(p!==null&&p!==undefined){
        if(b.tagName==='A'&&cls.indexOf(' pv ')>=0){e.preventDefault();pvShow(p,parseInt(b.getAttribute('data-n'),10)||0);return;}
        if(b.tagName==='BUTTON'&&cls.indexOf(' cp ')>=0){copyUrl(b);return;}
      }
      if(b.tagName==='BUTTON'&&cls.indexOf(' ae-edit ')>=0){
        var nm=b.getAttribute('data-ae')||'';
        var row=b;while(row&&row!==document&&!(row.classList&&row.classList.contains('api')))row=row.parentNode;
        aeOpenEdit(nm,b.getAttribute('data-iv')||'00:00:00',row);
        return;
      }
      if(b.tagName==='BUTTON'&&cls.indexOf(' ca-edit ')>=0){
        var nm=b.getAttribute('data-ca')||'';
        var row=b;while(row&&row!==document&&!(row.classList&&row.classList.contains('api')&&row.classList.contains('ca-api')))row=row.parentNode;
        fetch(BASE+'/_custom_apis',{cache:'no-store'}).then(function(r){return r.json()})
         .then(function(j){
           var f=[],t='',iv='00:00:00';(j.apis||[]).some(function(a){if(a.name===nm){f=a.folders||[];t=a.tags||'';iv=(j.intervals||{})['ca:'+nm]||'00:00:00';return true}return false});
           caOpenEdit(nm,f,t,row,iv);
         }).catch(function(){caOpenEdit(nm,[],null,row,'00:00:00')});
        return;
      }
      if(b.tagName==='BUTTON'&&cls.indexOf(' ca-del ')>=0){caDel(b.getAttribute('data-ca')||'');return;}
    }
    b=b.parentNode;
  }
});
function cfgMsg(t,c){var e=document.getElementById('cfgmsg');if(!e)return;e.textContent=t;e.className='cfgmsg show '+(c||'');}
/* 主题模式：标题栏图标，点击 跟随系统→浅色→深色 循环，仅本机保存 */
(function(){
  var btn=document.getElementById('themeIcon');
  if(!btn)return;
  var labels={auto:'跟随系统',light:'浅色',dark:'深色'};
  var seq=['auto','light','dark'];
  var TH_AUTO='<svg viewBox="0 0 24 24"><path d="M12 8a2.83 2.83 0 0 0 4 4 4 4 0 1 1-4-4"/><path d="M12 2v2"/><path d="M12 20v2"/><path d="m4.9 4.9 1.4 1.4"/><path d="m17.7 17.7 1.4 1.4"/><path d="M2 12h2"/><path d="M20 12h2"/><path d="m6.3 17.7-1.4 1.4"/><path d="m19.1 4.9-1.4 1.4"/></svg>';
  var TH_LIGHT='<svg viewBox="0 0 24 24"><path d="M12 3v2.25m6.364.386-1.591 1.591M21 12h-2.25m-.386 6.364-1.591-1.591M12 18.75V21m-4.773-4.227-1.591 1.591M5.25 12H3m4.227-4.773L5.636 5.636M15.75 12a3.75 3.75 0 1 1-7.5 0 3.75 3.75 0 0 1 7.5 0Z"/></svg>';
  var TH_DARK='<svg viewBox="0 0 24 24"><path d="M21.752 15.002A9.72 9.72 0 0 1 18 15.75c-5.385 0-9.75-4.365-9.75-9.75 0-1.33.266-2.597.748-3.752A9.753 9.753 0 0 0 3 11.25C3 16.635 7.365 21 12.75 21a9.753 9.753 0 0 0 9.002-5.998Z"/></svg>';
  var icons={auto:TH_AUTO,light:TH_LIGHT,dark:TH_DARK};
  var v=document.documentElement.getAttribute('data-theme')||'auto';
  if(!labels[v])v='auto';
  function render(nv){btn.innerHTML=icons[nv];btn.title='主题：'+labels[nv]+'（点击切换）';}
  render(v);
  btn.onclick=function(e){e.stopPropagation();
    var i=seq.indexOf(v);v=seq[(i+1)%seq.length];render(v);
    if(window.rpTheme)window.rpTheme(v);
  };
})();
var deepRiskAck=false;
function cfgDeepConfirm(onYes,onCancel){
  var box=document.getElementById('mfCfm');
  if(!box){if(onYes)onYes();return;}
  box.classList.add('risk');
  document.getElementById('mfCfmt').textContent='风险提示';
  document.getElementById('mfCfmt').style.color='#d92d20';
  document.getElementById('mfCfmd').textContent='开启后，魔术师和一致性体检会逐张解码检测全部图片。图片多或主机配置低时可能耗时很久甚至宕机。\\n扫描按小批量执行并保存进度，中断后可继续；随时关掉开关即可回到快速模式。\\n确认开启后请点击上方「保存并应用」生效。';
  document.getElementById('mfYes').textContent='确认开启';
  document.getElementById('mfNo').textContent='暂不开启';
  box.style.display='flex';
  document.getElementById('mfNo').onclick=function(){box.style.display='none';if(onCancel)onCancel();};
  document.getElementById('mfYes').onclick=function(){box.style.display='none';if(onYes)onYes();};
}
(function(){
  var chk=document.getElementById('f_deep_scan');if(!chk)return;
  chk.onchange=function(){
    if(this.checked&&!DEEP_SCAN_ENABLED&&!deepRiskAck){
      var self=this;self.checked=false;
      cfgDeepConfirm(function(){self.checked=true;deepRiskAck=true;});
    }
  };
})();
document.getElementById('save').onclick=function(){
  var btn=this;
  var deepOn=document.getElementById('f_deep_scan').checked;
  var saveCfg=function(){
  btn.disabled=true;cfgMsg('正在保存…','');
  var enc=encodeURIComponent;
  var body='port='+enc(document.getElementById('f_port').value)
    +'&image_root='+enc(document.getElementById('f_root').value)
    +'&cache_ttl='+enc(document.getElementById('f_ttl').value)
    +'&cleanup_uploads='+(document.getElementById('f_cleanup_uploads').checked?'1':'0')
    +'&deep_scan='+(deepOn?'1':'0');
  fetch(BASE+'/_config',{method:'POST',headers:{'Content-Type':'application/x-www-form-urlencoded'},body:body})
   .then(function(r){return r.json()}).then(function(j){
     btn.disabled=false;
     if(!j.ok){var t='保存失败：'+(j.error||'未知错误')+'（本次未保存任何设置）';cfgMsg(t,'warn');return;}
     DEEP_SCAN_ENABLED=deepOn;
     cfgMsg('已保存并生效：图库 '+j.image_root+' · 缓存 '+j.cache_ttl+' 秒','ok');
     if(j.restart){
       cfgMsg('端口已改为 '+j.port+'，正在重启服务…','ok');
       if(GATEWAY){setTimeout(function(){location.reload()},1800);}
       else{var u=location.protocol+'//'+location.hostname+':'+j.port+'/';
            setTimeout(function(){location.href=u},1600);}
     }else{
       msg('');
       setTimeout(function(){location.reload()},900);
     }
   }).catch(function(e){btn.disabled=false;var t='请求失败：'+e;cfgMsg(t,'warn')});
  };
  if(deepOn&&!DEEP_SCAN_ENABLED&&!deepRiskAck){
    cfgDeepConfirm(function(){deepRiskAck=true;saveCfg();});return;
  }
  saveCfg();
};
document.getElementById('reload').onclick=function(){
  var btn=this;btn.disabled=true;cfgMsg('正在重新扫描图库…','');
  fetch(BASE+'/_reload',{method:'POST'})
   .then(function(r){return r.json()}).then(function(j){
     btn.disabled=false;
     if(!j.ok){cfgMsg('刷新失败：'+(j.error||'未知错误'),'warn');return;}
     cfgMsg('已重新扫描，'+(j.restart?'服务正在重启':'缓存已清空'),'ok');
     setTimeout(function(){location.reload()},900);
   }).catch(function(e){btn.disabled=false;cfgMsg('请求失败：'+e,'warn')});
};
/* 一致性体检：只读检查；按钮执行检查并点亮结果图标，点图标才展开具体问题 */
(function(){
  var btn=document.getElementById('consistency');if(!btn)return;
  var icon=document.getElementById('chkicon');
  var ASK_SVG='<svg viewBox="0 0 24 24" width="17" height="17"><rect x="3" y="3" width="18" height="18" rx="3"/><path d="M9.7 9.4a2.4 2.4 0 1 1 3.8 2c-.9.7-1.5 1.1-1.5 2.3"/><circle cx="12" cy="16.8" r=".8" fill="currentColor" stroke="none"/></svg>';
  var OK_SVG='<svg viewBox="0 0 24 24" width="17" height="17"><rect x="3" y="3" width="18" height="18" rx="3"/><path d="M7.5 12.2l3 3 6-6.4"/></svg>';
  var BAD_SVG='<svg viewBox="0 0 24 24" width="17" height="17"><rect x="3" y="3" width="18" height="18" rx="3"/><path d="M12 7.2l4.6 8.2H7.4z"/><path d="M12 10.8v2.4"/><circle cx="12" cy="15.4" r=".7" fill="currentColor" stroke="none"/></svg>';
  var detail='',cls='';
  function setIcon(state){
    if(icon){
      icon.innerHTML=state==='ok'?OK_SVG:(state==='bad'?BAD_SVG:ASK_SVG);
      icon.title=state==='ok'?'体检正常，点击查看说明':(state==='bad'?'体检异常，点击查看具体问题':'未体检，点「一致性体检」开始');
    }
    btn.className=state==='ok'?'c-ok':(state==='bad'?'c-bad':'');
  }
  setIcon('idle');
  function showDetail(){
    var e=document.getElementById('checkmsg');if(!e||!detail)return;
    e.textContent=detail;e.className='cfgmsg show '+cls;
  }
  if(icon){
    icon.onclick=function(ev){ev.stopPropagation();showDetail()};
    icon.onkeydown=function(ev){if(ev.key==='Enter'||ev.key===' '){
      ev.preventDefault();ev.stopPropagation();showDetail()}};
  }
  btn.onclick=function(){
    var b=this;b.disabled=true;
    var cm=document.getElementById('checkmsg');if(cm)cm.className='cfgmsg';
    fetch(BASE+'/_consistency')
     .then(function(r){return r.json()}).then(function(j){
       b.disabled=false;
       if(typeof r_paintOvCheck==='function')r_paintOvCheck(j);
       var nl=String.fromCharCode(10);
       if(!j.ok){detail='检查失败：'+(j.error||'未知错误');cls='warn';setIcon('bad');return;}
       var issues=[];
       if(j.in_blacklist_with_file)issues.push('有 '+j.in_blacklist_with_file+' 个已拉黑的图片仍在分类目录里（魔术师会清理）');
       if(j.recorded_no_file)issues.push('有 '+j.recorded_no_file+' 条下载记录找不到对应文件（魔术师会补拉黑并清理记录）');
       if(j.file_no_record)issues.push('有 '+j.file_no_record+' 张采集图没有下载记录（多为手动复制）');
       if(j.backup_blacklist_hits)issues.push('备份目录里有 '+j.backup_blacklist_hits+' 个已拉黑的图片（魔术师会清理）');
       if(j.broken_images===null)issues.push('深度坏图扫描正在后台进行，完成后再查看坏图数量');
       if(!issues.length){detail='正常：索引、删除、拉黑三者一致。';cls='ok';setIcon('ok');return;}
       detail='不正常，发现 '+issues.length+' 项待处理：'+nl+'• '+issues.join(nl+'• ');cls='warn';setIcon('bad');
     }).catch(function(e){b.disabled=false;detail='请求失败：'+e;cls='warn';setIcon('bad')});
  };
})();
/* 概览状态卡片：一致性体检结果（只读，与设置页按钮共用 /_consistency 结果） */
function r_paintOvCheck(j){
  var e=document.getElementById('ovCheck');if(!e)return;
  if(!j||!j.ok){e.className='v warn';e.textContent='检查失败';return;}
  var n=(j.in_blacklist_with_file||0)+(j.recorded_no_file||0)
       +(j.file_no_record||0)+(j.backup_blacklist_hits||0);
  if(!n){e.className='v ok';e.textContent='正常';}
  else{e.className='v warn';e.textContent=n+' 项待处理';}
}
(function(){
  var e=document.getElementById('ovCheck');if(!e)return;
  fetch(BASE+'/_consistency',{cache:'no-store'})
   .then(function(r){return r.json()}).then(r_paintOvCheck)
   .catch(function(){r_paintOvCheck(null)});
})();
/* ---- Wallhaven collector (stage 1) ---- */
function esc(x){return String(x==null?'':x).replace(/&/g,'&amp;').replace(/</g,'&lt;')
  .replace(/>/g,'&gt;').replace(/"/g,'&quot;');}
function tpost(path,extra,cb){
  var p=[];
  for(var k in extra||{}){if(Object.prototype.hasOwnProperty.call(extra,k))p.push(encodeURIComponent(k)+'='+encodeURIComponent(extra[k]));}
  fetch(BASE+path,{method:'POST',headers:{'Content-Type':'application/x-www-form-urlencoded'},body:p.join('&')})
   .then(function(r){return r.json()}).then(cb)
   .catch(function(e){tmsg('请求失败：'+e,'warn')});
}
function tmsg(text,kind){
  var el=document.getElementById('tmsg');el.textContent=text;
  el.className='cfgmsg show'+(kind?' '+kind:'');
}
function clearMsg(){document.getElementById('tmsg').className='cfgmsg';}
function val(id){var e=document.getElementById(id);return e?String(e.value||'').trim():'';}
function maskFrom(p,n){var s='';for(var i=0;i<n;i++)s+=document.getElementById(p+i).checked?'1':'0';return s;}
function setMask(p,s){s=s||'';for(var i=0;i<3;i++){var el=document.getElementById(p+i);if(el)el.checked=s.charAt(i)==='1';}}
function daysFrom(){var s='';for(var d=1;d<=7;d++)if(document.getElementById('day'+d).checked)s+=String(d);return s;}
function setDays(s){s=s||'';for(var d=1;d<=7;d++)document.getElementById('day'+d).checked=s.indexOf(String(d))>=0;}
function ratiosFrom(){var a=[],els=document.querySelectorAll('#ratio_box input:checked');
  for(var i=0;i<els.length;i++)a.push(els[i].value);return a.join(',');}
function setRatios(s){var a=String(s||'').split(','),els=document.querySelectorAll('#ratio_box input');
  for(var i=0;i<els.length;i++)els[i].checked=a.indexOf(els[i].value)>=0;}
function sortFrom(){var els=document.querySelectorAll('#sort_box input');
  for(var i=0;i<els.length;i++)if(els[i].checked)return els[i].value;return 'hot';}
function setSort(s){s=s||'hot';var els=document.querySelectorAll('#sort_box input');
  for(var i=0;i<els.length;i++)els[i].checked=els[i].value===s;}
(function(){var box=document.getElementById('sort_box');if(!box)return;
  box.addEventListener('change',function(e){
    var t=e.target;if(!t||t.tagName!=='INPUT')return;
    if(!t.checked){t.checked=true;return;}   /* single-choice: keep one selected */
    var els=box.querySelectorAll('input');
    for(var i=0;i<els.length;i++)if(els[i]!==t)els[i].checked=false;
  });
})();
var apiKeySet=false;
function applyKeyState(set){
  apiKeySet=!!set;
  var el=document.getElementById('keystate');
  if(el){el.className='keydot'+(apiKeySet?' on':'');
    el.title=apiKeySet?'已设置 · 可选 Sketchy / NSFW':'未设置 · 仅 SFW';}
  var ov=document.getElementById('ovKey');
  if(ov){ov.textContent=apiKeySet?'已设置':'未设置';ov.className='v '+(apiKeySet?'ok':'warn');}
  var ids=['pur1','pur2'];
  for(var i=0;i<ids.length;i++){
    var x=document.getElementById(ids[i]);if(!x)continue;
    x.disabled=!apiKeySet;
    var l=document.getElementById(ids[i]+'_l');if(l)l.className=apiKeySet?'':'off';
  }
  if(!apiKeySet){for(i=0;i<ids.length;i++)document.getElementById(ids[i]).checked=false;}
}
document.getElementById('keysave').onclick=function(){
  var btn=this;btn.disabled=true;
  tpost('/_api_key',{api_key:document.getElementById('api_key').value},function(j){
    btn.disabled=false;
    if(j.ok){tmsg(j.message,'ok');applyKeyState(j.api_key_set);poll();}
    else tmsg(j.error||'保存失败','warn');
  });
};
function tcfgFromForm(){
  var cnt=parseInt(val('t_count'),10);
  if(isNaN(cnt)||cnt<1)cnt=24;
  if(cnt>480)cnt=480;
  return {type:'fetch',target:val('t_target'),count:cnt,
    categories:maskFrom('cat',3),purity:maskFrom('pur',3),
    ratios:ratiosFrom(),sorting:sortFrom(),
    short_edge:val('t_short'),start_page:val('t_start'),end_page:val('t_end'),
    min_favorites:val('t_minfav'),min_size_kb:val('t_minsize'),
    max_size_mb:val('t_maxsize'),query:'',api_key:'',
    clear_before:document.getElementById('t_clear').checked?'1':'0'};
}
function fillForm(cfg){
  setMask('cat',cfg.categories||'111');
  setMask('pur',cfg.purity||'100');
  setRatios(cfg.ratios||'');
  setSort(cfg.sorting||'hot');
  var map={t_target:'target',t_count:'count',t_short:'short_edge',
    t_start:'start_page',t_end:'end_page',t_minfav:'min_favorites',
    t_minsize:'min_size_kb',t_maxsize:'max_size_mb'};
  for(var id in map){if(Object.prototype.hasOwnProperty.call(map,id)){
    var el=document.getElementById(id);if(el)el.value=cfg[map[id]]==null?'':cfg[map[id]];}}
  document.getElementById('t_clear').checked=!!cfg.clear_before;
  applyKeyState(apiKeySet);
}
function resetForm(){
  document.getElementById('t_name').value='';
  document.getElementById('t_time').value='03:00';
  document.getElementById('t_enabled').value='1';
  setDays('1234567');
  fillForm(TDEF);
  editingId='';
}
var editingId='',tFormOpen=false,zFormOpen=false;
function taskFormPlace(form,row){
  if(!form)return;
  if(!form._home){form._home=form.parentNode;form._homeNext=form.nextSibling;}
  if(row&&row.parentNode)row.parentNode.insertBefore(form,row.nextSibling);
  else if(form._home){
    if(form._homeNext&&form._homeNext.parentNode===form._home)
      form._home.insertBefore(form,form._homeNext);
    else form._home.appendChild(form);
  }
}
var TSTATUS={'idle':'就绪','running':'采集中','stopping':'正在停止…','done':'已完成',
  'error':'失败','cancelled':'已停止','empty':'无匹配图'};
var DAYN={'1':'一','2':'二','3':'三','4':'四','5':'五','6':'六','7':'日'};
var SORTN={hot:'热门',toplist:'最近一周',favorites:'收藏量',views:'浏览量'};
var RATIOMAP={landscape:'横屏',portrait:'竖屏','1x1':'正方形',
  '16x9':'16:9','16x10':'16:10','3x2':'3:2','4x3':'4:3','5x4':'5:4',
  '21x9':'21:9','32x9':'32:9','48x9':'48:9',
  '9x16':'9:16','10x16':'10:16','9x18':'9:18'};
function ratioLabel(s){
  if(!s)return '';
  var a=String(s).split(','),out=[];
  for(var i=0;i<a.length;i++)out.push(RATIOMAP[a[i]]||a[i]);
  return out.join('/');
}
function dayLabel(s){
  s=s||'';if(!s)return '单次';
  var a=[];for(var i=0;i<s.length;i++)a.push('周'+(DAYN[s.charAt(i)]||s.charAt(i)));
  return '每周'+a.join('/');
}
function filterLabel(cfg){
  cfg=cfg||{};var r=[];
  if(cfg.categories&&cfg.categories!=='111')r.push('类型'+cfg.categories);
  if(cfg.purity&&cfg.purity!=='100')r.push('纯度'+cfg.purity);
  if(cfg.ratios)r.push('比例'+ratioLabel(cfg.ratios));
  r.push('第'+(cfg.start_page?cfg.start_page:'随机')+'页-'+(cfg.end_page?cfg.end_page:'不限'));
  r.push((SORTN[cfg.sorting]||cfg.sorting||'Hot')+'排序');
  return r.join(' · ');
}
/* 六个任务按钮按状态切换颜色与图标（方案 C） */
function taskBtns(t){
  var id=esc(t.id),stopping=t.running&&t.phase==='stopping',h='';
  var runOff='开始';
  h+='<button class="'+(t.enabled?'torange':'tgreen')+'" data-act="toggle" data-id="'+id+'" title="'+(t.enabled?'停用':'启用')+'">'+(t.enabled?TICO_MINUS:TICO_CHECK)+'<span class="at">'+(t.enabled?'停用':'启用')+'</span></button>';
  h+=(stopping?'<button class="torange" disabled data-act="stop"':(t.running?'<button class="tred" data-act="stop"':'<button class="tgreen" data-act="run"'))
    +' data-id="'+id+'" title="'+(stopping?'稍等':(t.running?'停止':runOff))+'">'
    +(t.running?TICO_STOP:TICO_RUN)+'<span class="at">'+(stopping?'稍等':(t.running?'停止':runOff))+'</span></button>';
  h+='<button data-act="edit" data-id="'+id+'" title="编辑">'+TICO_EDIT+'<span class="at">编辑</span></button>';
  h+='<button data-act="log" data-id="'+id+'" title="日志">'+TICO_LOG+'<span class="at">日志</span></button>';
  h+='<button class="tredol" data-act="delete" data-id="'+id+'" title="删除">'+TICO_DEL+'<span class="at">删除</span></button>';
  return h;
}
function renderTasks(tasks,now){
  var box=document.getElementById('tasklist');
  tasks=tasks.filter(function(t){return (t.type||'fetch')!=='compress';});
  if(!tasks.length){box.innerHTML='<p class="meta">还没有采集任务，点下方「新建任务」开始。</p>';return;}
  var h='';
  for(var i=0;i<tasks.length;i++){
    var t=tasks[i];
    var stopping=t.running&&t.phase==='stopping';
    var st=t.running?(stopping?'正在停止…':'运行中'):(TSTATUS[t.phase]||TSTATUS[t.last_status]||t.last_status||'就绪');
    var prog=t.running&&t.total>0?(' '+t.done+'/'+t.total+' 张'):'';
    var last=t.last_run?('上次 '+esc(t.last_run)+' · '+esc(t.last_count)+' 张'):'尚未运行';
    var due=(!t.running&&t.enabled&&t.time===now)?' · 本分钟待触发':'';
    h+='<div class="api"><div class="name"><b>'+esc(t.name)+'</b> '
      +'<span class="badge">'+esc(t.target)+'</span> '
      +'<span class="badge">'+esc(t.time)+' · '+esc(dayLabel(t.days))+'</span></div>';
    h+='<div class="note">'+esc(st)+esc(prog)+' · '+(t.enabled?'已启用':'已停用')
      +' · 每次 '+esc(t.count)+' 张 · '+esc(filterLabel(t.cfg))+'</div>';
    h+='<div class="note">'+esc(last)+esc(due)+'</div>';
    if(t.error)h+='<div class="note warn">'+esc(t.error)+'</div>';
    h+='<div class="acts tacts">';
    h+=taskBtns(t);
    h+='</div></div>';
  }
  box.innerHTML=h;
}
/* ---- image compression tasks (share the same task queue & scheduler) ---- */
var ZSTATUS={'idle':'就绪','running':'压缩中','stopping':'正在停止…','done':'已完成',
  'error':'失败','cancelled':'已停止','empty':'无需要处理'};
function zcfgLabel(cfg){
  cfg=cfg||{};var r=[];
  r.push('短边≤'+(cfg.max_height?cfg.max_height:'不限'));
  r.push('体积≤'+(cfg.max_size_mb?cfg.max_size_mb+'MB':'不限'));
  r.push('质量'+(cfg.q_min||85)+'-'+(cfg.q_max||98));
  r.push(cfg.to_jpg?'统一转JPG':'仅压JPG');
  if(cfg.recursive)r.push('含子目录');
  if(cfg.full_backup)r.push('全量备份');
  if(cfg.dedup_backup)r.push('去重备份');
  return r.join(' · ');
}
function renderZipTasks(tasks,now){
  var box=document.getElementById('zlist');
  tasks=tasks.filter(function(t){return t.type==='compress';});
  if(!tasks.length){box.innerHTML='<p class="meta">还没有压缩任务，点下方「新建压缩任务」开始。</p>';return;}
  var h='';
  for(var i=0;i<tasks.length;i++){
    var t=tasks[i];
    var stopping=t.running&&t.phase==='stopping';
    var st=t.running?(stopping?'正在停止…':'运行中'):(ZSTATUS[t.phase]||ZSTATUS[t.last_status]||t.last_status||'就绪');
    var prog=t.running&&t.total>0?(' '+t.done+'/'+t.total+' 张'):'';
    var last=t.last_run?('上次 '+esc(t.last_run)+' · '+esc(t.last_count)+' 张'):'尚未运行';
    var due=(!t.running&&t.enabled&&t.time===now)?' · 本分钟待触发':'';
    h+='<div class="api"><div class="name"><b>'+esc(t.name)+'</b> '
      +'<span class="badge">'+esc(t.time)+' · '+esc(dayLabel(t.days))+'</span></div>';
    h+='<div class="note">'+esc(st)+esc(prog)+' · '+(t.enabled?'已启用':'已停用')+' · '+zcfgLabel(t.cfg)+'</div>';
    h+='<div class="note">源：<code>'+esc((t.cfg&&t.cfg.src_dir)||'')+'</code></div>';
    h+='<div class="note">'+esc(last)+esc(due)+'</div>';
    if(t.error)h+='<div class="note warn">'+esc(t.error)+'</div>';
    h+='<div class="acts tacts">';
    h+=taskBtns(t);
    h+='</div></div>';
  }
  box.innerHTML=h;
}
function zDaysFrom(){var s='';for(var d=1;d<=7;d++)if(document.getElementById('zday'+d).checked)s+=String(d);return s;}
function zSetDays(s){s=s||'';for(var d=1;d<=7;d++)document.getElementById('zday'+d).checked=s.indexOf(String(d))>=0;}
function zCfgFromForm(){
  return {type:'compress',src_dir:val('z_src'),backup_dir:val('z_backup'),
    max_height:val('z_height'),max_size_mb:val('z_size'),
    q_max:val('z_qmax'),q_min:val('z_qmin'),
    to_jpg:document.getElementById('z_tojpg').checked?'1':'0',
    recursive:document.getElementById('z_rec').checked?'1':'0',
    full_backup:document.getElementById('z_fullbackup').checked?'1':'0',
    dedup_backup:document.getElementById('z_dedupbackup').checked?'1':'0'};
}
function zFillForm(cfg){
  var map={z_src:'src_dir',z_backup:'backup_dir',z_height:'max_height',
    z_size:'max_size_mb',z_qmax:'q_max',z_qmin:'q_min'};
  for(var id in map){if(Object.prototype.hasOwnProperty.call(map,id)){
    var el=document.getElementById(id);if(el)el.value=cfg[map[id]]==null?'':cfg[map[id]];}}
  document.getElementById('z_tojpg').checked=String(cfg.to_jpg)!=='0';
  document.getElementById('z_rec').checked=String(cfg.recursive)==='1';
  document.getElementById('z_fullbackup').checked=String(cfg.full_backup)==='1';
  document.getElementById('z_dedupbackup').checked=String(cfg.dedup_backup)==='1';
}
function zResetForm(){
  document.getElementById('z_name').value='';
  document.getElementById('z_time').value='03:00';
  document.getElementById('z_enabled').value='1';
  zSetDays('1234567');
  zFillForm(CDEF);
  zEditingId='';
}
var zEditingId='';
var knownTasks={};
var tlogTaskId='',zlogTaskId='';
/* 概览里的采集 / 压缩运行状态汇总（数据来自 /_tasks 轮询） */
function overviewTaskStatus(){
  var f={n:0,en:0,run:null,last:null},z={n:0,en:0,run:null,last:null};
  for(var id in knownTasks){var t=knownTasks[id],isZip=(t.type==='compress'),g=isZip?z:f;
    g.n++;if(t.enabled)g.en++;
    if(t.running&&!g.run)g.run=t;
    if(t.last_run&&(!g.last||t.last_run>g.last.last_run))g.last=t;
  }
  function text(g,isZip,doing){
    var e=document.getElementById(isZip?'ovZip':'ovFetch');if(!e)return;
    if(g.run){e.className='v ok';e.textContent=doing+' · '+(g.run.done||0)+'/'+(g.run.total||0);return;}
    if(!g.n){e.className='v';e.textContent='无任务';return;}
    var s=g.en+' 启用 / '+g.n+' 个',dict=isZip?ZSTATUS:TSTATUS;
    if(g.last&&g.last.last_status)s+=' · '+(dict[g.last.last_status]||g.last.last_status);
    e.className='v';e.textContent=s;
  }
  text(f,false,'采集中');text(z,true,'压缩中');
}
/* 轮询退避：有任务运行时快刷，空闲时慢刷；后台暂停；失败指数退避 */
var POLL_ACTIVE_MS=3000,POLL_IDLE_MS=20000,POLL_FAIL_BASE_MS=5000,POLL_FAIL_MAX=3;
var _pollTimer=null,_pollFails=0;
function schedulePoll(delay){
  if(_pollTimer){clearTimeout(_pollTimer);_pollTimer=null;}
  if(document.hidden)return;
  _pollTimer=setTimeout(poll,delay);
}
function poll(){
  if(_pollTimer){clearTimeout(_pollTimer);_pollTimer=null;}
  fetch(BASE+'/_tasks',{cache:'no-store'})
   .then(function(r){return r.json()}).then(function(j){
     if(!j.ok)throw new Error('tasks poll failed');
     applyKeyState(j.api_key_set);
     knownTasks={};for(var i=0;i<j.tasks.length;i++)knownTasks[j.tasks[i].id]=j.tasks[i];
     if(!tFormOpen)renderTasks(j.tasks,j.now);
     if(!zFormOpen)renderZipTasks(j.tasks,j.now);
     overviewTaskStatus();
     var running=null,zipRunning=null;
     for(var id in knownTasks){var tk=knownTasks[id];if(tk.running){
       if(tk.type==='compress'){if(!zipRunning)zipRunning=tk;}
       else if(!running)running=tk;}}
     if(running){
       var box=document.getElementById('tlog');box.style.display='block';tlogTaskId=running.id;
     }
     if(zipRunning){
       var zbox=document.getElementById('zlog');zbox.style.display='block';zlogTaskId=zipRunning.id;
     }
     /* 任务结束后 running 变空，但日志框仍打开：继续同步最后的收尾行，
        不再需要手动再点一次「日志」按钮 */
     if(tlogTaskId&&knownTasks[tlogTaskId]){
       var box=document.getElementById('tlog');
       if(box.style.display!=='none'){
         var txt=(knownTasks[tlogTaskId].log||[]).join(String.fromCharCode(10))||'（暂无日志）';
         if(box.textContent!==txt){box.textContent=txt;box.scrollTop=box.scrollHeight;}
       }
     }
     if(zlogTaskId&&knownTasks[zlogTaskId]){
       var zbox=document.getElementById('zlog');
       if(zbox.style.display!=='none'){
         var txt=(knownTasks[zlogTaskId].log||[]).join(String.fromCharCode(10))||'（暂无日志）';
         if(zbox.textContent!==txt){zbox.textContent=txt;zbox.scrollTop=zbox.scrollHeight;}
       }
     }
     _pollFails=0;
     schedulePoll((running||zipRunning)?POLL_ACTIVE_MS:POLL_IDLE_MS);
   }).catch(function(){_pollFails=Math.min(_pollFails+1,POLL_FAIL_MAX);schedulePoll(POLL_FAIL_BASE_MS*Math.pow(2,_pollFails-1));});
}
document.getElementById('tasklist').addEventListener('click',function(e){
  var b=e.target.closest('button[data-act]');if(!b)return;
  var act=b.getAttribute('data-act'),id=b.getAttribute('data-id'),t=knownTasks[id];
  if(act==='edit'&&t){
    var form=document.getElementById('tformbox');
    taskFormPlace(form,b.closest('.api'));
    form.open=true;tFormOpen=true;
    editingId=id;
    document.getElementById('t_name').value=t.name;
    document.getElementById('t_time').value=t.time;
    document.getElementById('t_enabled').value=t.enabled?'1':'0';
    setDays(t.days||'');
    fillForm(t.cfg||TDEF);
    document.getElementById('tformbox').open=true;
    document.getElementById('t_name').scrollIntoView({block:'center'});
    clearMsg();
  }else if(act==='log'&&t){
    tlogTaskId=id;
    var box=document.getElementById('tlog');box.style.display='block';
    box.textContent=(t.log&&t.log.length)?t.log.join(String.fromCharCode(10)):'（暂无日志）';
    box.scrollTop=box.scrollHeight;
  }else if(act==='delete'){
    if(!window.confirm('确定删除这个采集任务？'))return;
    tpost('/_tasks/delete',{id:id},function(j){
      if(j.ok){tmsg('任务已删除','ok');poll();}else tmsg(j.error||'删除失败','warn');});
  }else if(act==='toggle'){
    tpost('/_tasks/toggle',{id:id},function(j){if(j.ok)poll();else tmsg(j.error||'操作失败','warn');});
  }else if(act==='run'){
    clearMsg();tpost('/_tasks/run',{id:id},function(j){if(j.ok){tmsg('任务已加入执行队列','ok');poll();}else tmsg(j.error||'启动失败','warn');});
  }else if(act==='stop'){
    tpost('/_tasks/stop',{id:id},function(j){if(j.ok)poll();else tmsg(j.error||'停止失败','warn');});
  }
});
document.getElementById('tnew').onclick=function(){var f=document.getElementById('tformbox');taskFormPlace(f,null);resetForm();f.open=true;tFormOpen=true;clearMsg();document.getElementById('t_name').scrollIntoView({block:'center'});};
document.getElementById('tcancel').onclick=function(){var f=document.getElementById('tformbox');taskFormPlace(f,null);resetForm();f.open=false;tFormOpen=false;clearMsg();poll();};
document.getElementById('tsave').onclick=function(){
  var btn=this;btn.disabled=true;clearMsg();
  var body=tcfgFromForm();
  body.id=editingId;
  body.name=val('t_name');
  body.time=val('t_time');
  body.days=daysFrom();
  body.enabled=val('t_enabled');
  tpost('/_tasks/save',body,function(j){
    btn.disabled=false;
    if(!j.ok){tmsg('保存失败：'+(j.error||'未知错误'),'warn');return;}
    tmsg('任务已保存','ok');var f=document.getElementById('tformbox');taskFormPlace(f,null);resetForm();f.open=false;tFormOpen=false;poll();
  });
};
function zmsg(text,kind){
  var el=document.getElementById('zmsg');el.textContent=text;
  el.className='cfgmsg show'+(kind?' '+kind:'');
}
function zclearMsg(){document.getElementById('zmsg').className='cfgmsg';}
document.getElementById('zlist').addEventListener('click',function(e){
  var b=e.target.closest('button[data-act]');if(!b)return;
  var act=b.getAttribute('data-act'),id=b.getAttribute('data-id'),t=knownTasks[id];
  if(act==='edit'&&t){
    var form=document.getElementById('zformbox');
    taskFormPlace(form,b.closest('.api'));
    form.open=true;zFormOpen=true;
    zEditingId=id;
    document.getElementById('z_name').value=t.name;
    document.getElementById('z_time').value=t.time;
    document.getElementById('z_enabled').value=t.enabled?'1':'0';
    zSetDays(t.days||'');
    zFillForm(t.cfg||CDEF);
    document.getElementById('zformbox').open=true;
    document.getElementById('z_name').scrollIntoView({block:'center'});
    zclearMsg();
  }else if(act==='log'&&t){
    zlogTaskId=id;
    var box=document.getElementById('zlog');box.style.display='block';
    box.textContent=(t.log&&t.log.length)?t.log.join(String.fromCharCode(10)):'（暂无日志）';
    box.scrollTop=box.scrollHeight;
  }else if(act==='delete'){
    if(!window.confirm('确定删除这个压缩任务？'))return;
    tpost('/_tasks/delete',{id:id},function(j){
      if(j.ok){zmsg('任务已删除','ok');poll();}else zmsg(j.error||'删除失败','warn');});
  }else if(act==='toggle'){
    tpost('/_tasks/toggle',{id:id},function(j){if(j.ok)poll();else zmsg(j.error||'操作失败','warn');});
  }else if(act==='run'){
    zclearMsg();tpost('/_tasks/run',{id:id},function(j){if(j.ok){zmsg('任务已加入执行队列','ok');poll();}else zmsg(j.error||'启动失败','warn');});
  }else if(act==='stop'){
    tpost('/_tasks/stop',{id:id},function(j){if(j.ok)poll();else zmsg(j.error||'停止失败','warn');});
  }
});
document.getElementById('znew').onclick=function(){var f=document.getElementById('zformbox');taskFormPlace(f,null);zResetForm();f.open=true;zFormOpen=true;zclearMsg();document.getElementById('z_name').scrollIntoView({block:'center'});};
document.getElementById('zcancel').onclick=function(){var f=document.getElementById('zformbox');taskFormPlace(f,null);zResetForm();f.open=false;zFormOpen=false;zclearMsg();poll();};
document.getElementById('zsave').onclick=function(){
  var btn=this;btn.disabled=true;zclearMsg();
  var body=zCfgFromForm();
  body.id=zEditingId;
  body.name=val('z_name');
  body.time=val('z_time');
  body.days=zDaysFrom();
  body.enabled=val('z_enabled');
  tpost('/_tasks/save',body,function(j){
    btn.disabled=false;
    if(!j.ok){zmsg('保存失败：'+(j.error||'未知错误'),'warn');return;}
    zmsg('任务已保存','ok');var f=document.getElementById('zformbox');taskFormPlace(f,null);zResetForm();f.open=false;zFormOpen=false;poll();
  });
};
document.addEventListener('visibilitychange',function(){
  if(document.hidden){if(_pollTimer){clearTimeout(_pollTimer);_pollTimer=null;}}
  else{poll();}
});
poll();
/* 全局悬浮魔术师：独立于预览确认框，所有面板可用；接口 category 留空=只统计全局 */
(function(){
  var fab=document.getElementById('magicFab');if(!fab)return;
  fab.innerHTML=PV_ICO_MAGIC+'<span class="mfab-t">魔术师</span>';
  function mfAsk(title,desc,okText,onYes,danger){
    var box=document.getElementById('mfCfm'),ct=document.getElementById('mfCfmt');
    box.classList.remove('risk');
    document.getElementById('mfNo').textContent='取消';
    ct.textContent=title;ct.style.color=danger?'#d92d20':'';
    document.getElementById('mfCfmd').textContent=desc;
    document.getElementById('mfYes').textContent=okText||'确定';
    box.style.display='flex';
    document.getElementById('mfNo').onclick=function(){box.style.display='none';};
    document.getElementById('mfYes').onclick=function(){box.style.display='none';if(onYes)onYes();};
  }
  window.mfAsk=mfAsk;   /* 供自定义接口删除确认复用 */
  function mfRun(){
    if(fab.disabled)return;
    var old=fab.title;fab.disabled=true;fab.title='处理中…';
    fetch(BASE+'/_image/magician',{method:'POST',
      headers:{'Content-Type':'application/x-www-form-urlencoded'},body:'cat='})
     .then(function(r){return r.json()}).then(function(j){
       fab.disabled=false;fab.title=old;
       if(!j.ok){mfAsk('魔术师失败',j.error||'未知错误','知道了',null);return;}
       if(j.deep_pending){
         mfAsk('魔术师 · 深度扫描已启动',
           '索引补齐、补拉黑、全局清理已完成。坏图检测正在后台逐张进行，可继续使用页面，完成后会提示结果。',
           '知道了',function(){rpDeepPoll(function(s){
             mfAsk('魔术师完成（深度扫描）',rpDeepText(j,s),'知道了',function(){location.reload()});
           })});
         return;
       }
       if(j.deep_busy){
         mfAsk('魔术师','已有深度扫描在后台运行，请等它结束后再试。','知道了',null);return;
       }
       mfAsk('魔术师完成',
         '补齐索引：新增 '+(j.records_added||0)+' 条记录；\\n补拉黑：新拉黑 '+j.added+' 个 ID（黑名单共 '+j.total+' 个）；\\n全局清理：共删除 '+j.removed+' 张（采集图 '+j.collected_removed+' / 自传图 '+j.upload_removed+'；备份目录 '+j.in_backup+' 张）；\\n坏图清理：删除 '+(j.bad_removed||0)+' 张、清记录 '+(j.bad_records||0)+' 条；\\n同步清理失效下载记录 '+j.records_removed+' 条。',
         '知道了',function(){location.reload()});
     }).catch(function(e){fab.disabled=false;fab.title=old;mfAsk('魔术师失败',String(e),'知道了',null)});
  }
  function mfMagic(){
    var tip=CLEANUP_UPLOADS
      ? '采集图会加入黑名单；自传图按内容指纹记录墓碑，副本会一起删除。'
      : '加入全局黑名单，所有副本都会一起删除。自传图不受影响。';
    var normalDesc='① 补齐缺失的图片索引（有图无记录）；\\n② 补录全局黑名单并清理失效下载记录；\\n③ 全局清理已进黑名单的图片；\\n④ '
      +(DEEP_SCAN_ENABLED?'深度检测并清理损坏图片（逐张解码，后台执行）':'按容器尾标记清理损坏的图片和下载记录')
      +(CLEANUP_UPLOADS?'；\\n⑤ 按内容指纹清理删除过的自传图副本。':'');
    var ask=function(est,deepEst){
      if(DEEP_SCAN_ENABLED)normalDesc+='\\n预估全库深度扫描约 '+deepEst+' 秒，后台执行，可中途离开页面。';
      if(est>=50)mfAsk('大批量清理 · 请确认',
        '本次预计清理约 '+est+' 张图片（已拉黑的副本 + 已损坏图），删除后不可恢复。\\n'+tip,
        '确认清理 '+est+' 张',mfRun,true);
      else mfAsk('魔术师 · 批量拉黑并清理',normalDesc,'开始',mfRun);
    };
    fetch(BASE+'/_consistency',{cache:'no-store'})
      .then(function(r){return r.json()})
      .then(function(j){ask((j.in_blacklist_with_file||0)+(j.backup_blacklist_hits||0)+(j.broken_images||0),j.deep_est||0)})
      .catch(function(){ask(0,0)});
  }
  fab.onclick=mfMagic;
})();
</script></body></html>""")


def index_page(host_header, cfg, base=""):
    cats = categories()
    auto_push = load_push_intervals()
    st = root_status(cfg)
    rows = []
    for name in sorted([n for n in cats if n]):
        count = len(cats[name])
        err = _scan_errors.get(name)
        if err:
            acts = '<span class="kv">接口暂不可用</span>'
            note = ('<div class="note warn">目录无读取权限（%s）→ 请在 文件管理 → 详细信息 → '
                    '权限 → 高级 中启用继承父级权限（应用设置里无法单独授权子目录）</div>'
                    % html.escape(err))
        else:
            encoded = quote(name)
            ae_btn = ('<button class="ae-edit" data-ae="%s" data-iv="%s" title="编辑推送频率">'
                     '<svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 20h9"/><path d="M16.5 3.5a2.121 2.121 0 0 1 3 3L7 19l-4 1 1-4L16.5 3.5z"/></svg><span class="at">编辑</span></button>'
                     % (html.escape(name),
                        html.escape(auto_push.get("auto:" + name.casefold(), "00:00:00"))))
            acts = ae_btn + ('<a class="pv" href="%s/%s" data-p="%s" data-n="%d" target="_blank" title="预览"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2.036 12.322a1.012 1.012 0 0 1 0-.639C3.423 7.51 7.36 4.5 12 4.5c4.638 0 8.573 3.007 9.963 7.178.07.207.07.431 0 .639C20.577 16.49 16.64 19.5 12 19.5c-4.638 0-8.573-3.007-9.963-7.178Z"/><path d="M15 12a3 3 0 1 1-6 0 3 3 0 0 1 6 0Z"/></svg><span class="at">预览</span></a>'
                    '<button class="cp" data-p="%s" data-seq="1" title="顺序图 API"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M10 12h11"/><path d="M10 18h11"/><path d="M10 6h11"/><path d="M4 10h2"/><path d="M4 6h1v4"/><path d="M6 18H4c0-1 2-2 2-3s-1-1.5-2-1"/></svg><span class="at">顺序图 API</span><svg class="ac" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m4.5 12.75 6 6 9-13.5"/></svg></button>'
                    '<button class="cp" data-p="%s" title="随机图 API"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m18 14 4 4-4 4"/><path d="m18 2 4 4-4 4"/><path d="M2 18h1.973a4 4 0 0 0 3.3-1.7l5.454-8.6a4 4 0 0 1 3.3-1.7H22"/><path d="M2 6h1.972a4 4 0 0 1 3.6 2.2"/><path d="M22 18h-6.041a4 4 0 0 1-3.3-1.8l-.359-.45"/></svg><span class="at">随机图 API</span><svg class="ac" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m4.5 12.75 6 6 9-13.5"/></svg></button>'
                    % (html.escape(base), html.escape(encoded),
                       html.escape(encoded), count, html.escape(encoded), html.escape(encoded)))
            note = ('<div class="note kv">目录为空，或图片格式不被支持。</div>'
                    if count == 0 else "")
        rows.append(
            '<div class="api"><div class="name"><code>%s</code></div>'
            '<div class="num">%d 张</div><div class="acts">%s</div>%s</div>'
            % (html.escape(name), count, acts, note)
        )
    custom_rows = []
    custom_tags = load_custom_api_tags()
    for name in load_custom_apis():
        pool, folders = custom_api_pool(name, cats)
        encoded = quote(name)
        tag_text = (custom_tags.get(name) or "").strip()
        acts = ('<button class="ca-edit" data-ca="%s" title="编辑"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M12 20h9"/><path d="M16.5 3.5a2.121 2.121 0 0 1 3 3L7 19l-4 1 1-4L16.5 3.5z"/></svg><span class="at">编辑</span></button>'
                '<button class="ca-del" data-ca="%s" title="删除"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M3 6h18"/><path d="M8 6V4h8v2"/><path d="M19 6l-1 14H6L5 6"/><path d="M10 11v6M14 11v6"/></svg><span class="at">删除</span></button>'
                % (html.escape(name), html.escape(name)))
        if not _scan_errors:
            acts += (
                '<a class="pv" href="%s/%s" data-p="%s" data-n="%d" target="_blank" title="预览"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M2.036 12.322a1.012 1.012 0 0 1 0-.639C3.423 7.51 7.36 4.5 12 4.5c4.638 0 8.573 3.007 9.963 7.178.07.207.07.431 0 .639C20.577 16.49 16.64 19.5 12 19.5c-4.638 0-8.573-3.007-9.963-7.178Z"/><path d="M15 12a3 3 0 1 1-6 0 3 3 0 0 1 6 0Z"/></svg><span class="at">预览</span></a>'
                '<button class="cp" data-p="%s" data-seq="1" title="顺序图 API"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M10 12h11"/><path d="M10 18h11"/><path d="M10 6h11"/><path d="M4 10h2"/><path d="M4 6h1v4"/><path d="M6 18H4c0-1 2-2 2-3s-1-1.5-2-1"/></svg><span class="at">顺序图 API</span><svg class="ac" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m4.5 12.75 6 6 9-13.5"/></svg></button>'
                '<button class="cp" data-p="%s" title="随机图 API"><svg class="ai" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m18 14 4 4-4 4"/><path d="m18 2 4 4-4 4"/><path d="M2 18h1.973a4 4 0 0 0 3.3-1.7l5.454-8.6a4 4 0 0 1 3.3-1.7H22"/><path d="M2 6h1.972a4 4 0 0 1 3.6 2.2"/><path d="M22 18h-6.041a4 4 0 0 1-3.3-1.8l-.359-.45"/></svg><span class="at">随机图 API</span><svg class="ac" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="m4.5 12.75 6 6 9-13.5"/></svg></button>'
                % (html.escape(base), html.escape(encoded), html.escape(encoded),
                   len(pool or []), html.escape(encoded), html.escape(encoded)))
        drag = ('<button class="ca-drag" type="button" data-ca="%s" title="拖动排序" aria-label="拖动排序">'
                '<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="9" cy="6" r="1.5"/>'
                '<circle cx="15" cy="6" r="1.5"/><circle cx="9" cy="12" r="1.5"/>'
                '<circle cx="15" cy="12" r="1.5"/><circle cx="9" cy="18" r="1.5"/>'
                '<circle cx="15" cy="18" r="1.5"/></svg></button>' % html.escape(name))
        custom_rows.append(
            ('<div class="api ca-api" data-ca="%s">' % html.escape(name)) + drag
            + ('<div class="name"><code>%s</code></div>'
               '<div class="num">%d 张</div>'
               '<div class="ca-mbar"><span class="ca-tag ca-mtag">%s</span><div class="acts">%s</div></div>'
               '<div class="note kv"><span class="ca-tag ca-dtag">%s</span><span class="ca-dsep"> · </span>已聚合：%s</div></div>'
               % (html.escape(name), len(pool or []),
                  html.escape(tag_text or "聚合文件夹"), acts,
                  html.escape(tag_text or "聚合文件夹"),
                  html.escape("、".join(folders or [])) or "(无有效文件夹)")))
    if "" in cats:
        rows.append('<div class="api"><div class="name"><code>根目录散图</code></div>'
                    '<div class="num">%d 张</div>'
                    '<div class="acts kv">放在根目录下、不属于任何分类</div></div>'
                    % len(cats[""]))
    auto_rows = rows
    if not rows and not custom_rows:
        auto_rows.append('<div class="api kv">还没有找到图片。'
                         '在图片根目录里新建子文件夹并放入图片即可。</div>')
    custom_count = len(custom_rows)
    if not custom_rows:
        custom_rows = ['<div class="api kv">还没有聚合接口。点右上角圆形「+」按钮，把多个文件夹聚合成一个接口。</div>']
    stored = ""
    try:
        with open(CONFIG_PATH, "r", encoding="utf-8") as fh:
            stored = (json.load(fh).get("image_root") or "")
    except (OSError, ValueError):
        pass
    # New-task defaults follow the table: 0 = unlimited/random, Hot sorting.
    # The API key is global and never echoed into the task form.
    tdef = json.dumps(FETCH_DEFAULTS, ensure_ascii=False)
    cdef = json.dumps(COMPRESS_DEFAULTS, ensure_ascii=False)
    push_conf = load_push_intervals()
    push_rows = []
    for _n in sorted(n for n in cats if n):
        _key = "auto:" + _n.casefold()
        push_rows.append('<div class="pushrow"><span title="%s">%s</span>'
                         '<input type="text" data-push="%s" value="%s" placeholder="00:00:00"></div>'
                         % (html.escape(_n), html.escape(_n), html.escape(_key),
                            html.escape(push_conf.get(_key, "00:00:00"))))
    for _n in load_custom_apis():
        _key = "ca:" + _n.casefold()
        push_rows.append('<div class="pushrow"><span title="%s">%s</span>'
                         '<input type="text" data-push="%s" value="%s" placeholder="00:00:00"></div>'
                         % (html.escape(_n), html.escape(_n), html.escape(_key),
                            html.escape(push_conf.get(_key, "00:00:00"))))
    if not push_rows:
        push_rows = ['<div class="kv">暂无接口</div>']
    return PAGE.substitute(
        title=APP_TITLE, version=VERSION, port=cfg["port"], tdef=tdef, cdef=cdef,
        theme=cfg["theme"],
        root=html.escape(cfg["image_root"]),
        # config.json is intentionally empty when the root is auto-detected
        # from fnOS TRIM_DATA_ACCESSIBLE_PATHS. Still show the effective path
        # in the input, otherwise the browser renders a misleading example.
        root_value=html.escape(stored or cfg["image_root"]),
        state=html.escape(st["hint"]),
        stateclass="ok" if st["readable"] and not _scan_errors else "warn",
        gwstate="已就绪" if GATEWAY_READY else "未启用（仅局域网直连可用）",
        gwclass="ok" if GATEWAY_READY else "warn",
        gwurl=GATEWAY_PREFIX + "/",
        direct=direct_base(cfg, host_header),
        base=base, gateway="true" if base else "false",
        apicount=len([n for n in cats if n]),
        imgcount=sum(len(v) for v in cats.values()),
        ttl=cfg["cache_ttl"], rows="\n".join(custom_rows),
        autoRows="\n".join(auto_rows), autocount=len(auto_rows),
        customcount=custom_count,
        cupchecked=" checked" if cfg.get("cleanup_uploads") else "",
        cleanupuploads="true" if cfg.get("cleanup_uploads") else "false",
        deepchecked=" checked" if cfg.get("deep_scan") else "",
        deepenabled="true" if cfg.get("deep_scan") else "false",
        pushRows="\n".join(push_rows),
    ).encode("utf-8")


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"
    server_version = "RanPix/" + VERSION

    def log_message(self, fmt, *args):
        log("%s %s" % (self.address_string(), fmt % args))

    def _is_gateway(self):
        """网关请求走独立 Unix Socket（get_request 硬编码 'unix'）；TCP 直连是 IP。"""
        return bool(self.client_address) and self.client_address[0] == "unix"

    def _direct_denied(self, path):
        """TCP 直连只允许图片 API 与精简健康检查；管理接口/管理页一律拒绝。"""
        if self._is_gateway():
            return False
        if path == "/_health":
            return False
        if path in ("/", "/index.html"):
            return True
        name = path.lstrip("/")
        if name and not name.startswith("_") and SAFE_NAME.match(name) and ".." not in name:
            return False
        return True

    def split_path(self):
        """Strip the fnOS gateway prefix and return (base_prefix, path)."""
        path = unquote(urlparse(self.path).path)
        lower = path.lower()
        prefix = GATEWAY_PREFIX.lower()
        if lower == prefix or lower.startswith(prefix + "/"):
            return GATEWAY_PREFIX, path[len(GATEWAY_PREFIX):] or "/"
        return "", path

    def _send(self, code, body, ctype, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store, no-cache, must-revalidate, max-age=0")
        self.send_header("Pragma", "no-cache")
        for key, value in (extra or {}).items():
            self.send_header(key, value)
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def send_json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False, indent=2).encode("utf-8"),
                   "application/json; charset=utf-8")

    def send_text(self, text, code=404):
        self._send(code, text.encode("utf-8"), "text/plain; charset=utf-8")

    def send_image(self, path):
        ext = os.path.splitext(path)[1].lower()
        try:
            st = os.stat(path)
            size = st.st_size
            fh = open(path, "rb")
        except OSError:
            return self.send_text("Image not readable.", 500)
        # ETag 随内容变化（mtime+size）；旋转/重采/删除都改 mtime，天然失效
        etag = '"%x-%x"' % (int(st.st_mtime * 1000), size)
        inm = self.headers.get("If-None-Match", "")
        if inm and etag in [x.strip() for x in inm.split(",")]:
            fh.close()
            self.send_response(304)
            self.send_header("ETag", etag)
            self.send_header("Cache-Control", "no-cache")
            self.end_headers()
            return
        self.send_response(200)
        self.send_header("Content-Type", MIME.get(ext, "application/octet-stream"))
        self.send_header("Content-Length", str(size))
        self.send_header("ETag", etag)
        self.send_header("Cache-Control", "no-cache")
        self.end_headers()
        with fh:
            if self.command != "HEAD":
                try:
                    shutil.copyfileobj(fh, self.wfile, 262144)
                except (BrokenPipeError, ConnectionResetError):
                    pass

    def send_rate_limited(self, retry):
        body = ("请求过于频繁，请 %d 秒后重试。" % retry).encode("utf-8")
        self.send_response(429)
        self.send_header("Content-Type", "text/plain; charset=utf-8")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Retry-After", str(retry))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        if self.command != "HEAD":
            self.wfile.write(body)

    def push_client_key(self, query, order):
        """顺序图按 token 区分客户端；随机图按 X-Forwarded-For 首段或直连 IP。"""
        if order == "seq":
            tok = query.get("t", [""])[0]
            if SAFE_SEQ_TOKEN.match(tok or ""):
                return "t:" + tok
            return "t:" + SEQ_DEFAULT
        fwd = self.headers.get("X-Forwarded-For", "")
        if fwd:
            ip = fwd.split(",")[0].strip()
            if ip:
                return "ip:" + ip
        return "ip:" + (self.client_address[0] if self.client_address else "?")

    def push_check(self, api_name, is_custom, client):
        """间隔内命中则返回上次那张图路径；未配置/已过期返回 None。"""
        sec = push_interval_for(api_name, is_custom)
        if not sec:
            return None
        key = (client, ("ca:" if is_custom else "auto:") + api_name.casefold())
        now = time.time()
        with _push_lock:
            push_cleanup_state(now)
            prev = _push_state.get(key)
            if prev and now - prev[0] < sec:
                if prev[1] and os.path.isfile(prev[1]):
                    return prev[1]
        return None

    def push_record(self, api_name, is_custom, client, path):
        sec = push_interval_for(api_name, is_custom)
        if not sec:
            return
        key = (client, ("ca:" if is_custom else "auto:") + api_name.casefold())
        with _push_lock:
            _push_state[key] = (time.time(), path)

    def brand_icon(self):
        here = os.path.dirname(os.path.abspath(__file__))
        for p in (os.path.join(here, "ui", "images", "brand.png"),
                  os.path.join(os.path.dirname(here), "ui", "images", "brand.png")):
            try:
                with open(p, "rb") as fh:
                    return self._send(200, fh.read(), "image/png")
            except OSError:
                continue
        return self.icon()

    def favicon_icon(self):
        here = os.path.dirname(os.path.abspath(__file__))
        for p in (os.path.join(here, "ui", "images", "favicon.png"),
                  os.path.join(os.path.dirname(here), "ui", "images", "favicon.png")):
            try:
                with open(p, "rb") as fh:
                    return self._send(200, fh.read(), "image/png")
            except OSError:
                continue
        return self.icon()

    def icon(self):
        here = os.path.dirname(os.path.abspath(__file__))
        for p in (os.path.join(here, "ui", "images", "icon_64.png"),
                  os.path.join(os.path.dirname(here), "ui", "images", "icon_64.png")):
            try:
                with open(p, "rb") as fh:
                    return self._send(200, fh.read(), "image/png")
            except OSError:
                continue
        return self.send_text("", 204)

    def handle_config(self, form):
        def val(key):
            return (form.get(key) or [""])[0].strip()
        cfg = load_config()
        old_port = cfg["port"]
        port = valid_port(val("port"))
        if not port:
            return self.send_json({"ok": False, "error": "端口需为 1024-65535 的数字"}, 400)
        root, err = valid_root(val("image_root"))
        if err:
            return self.send_json({"ok": False, "error": err}, 400)
        ttl = valid_ttl(val("cache_ttl")) or 30
        theme = cfg["theme"]  # 主题由各设备本地保存，配置保存不再改动它
        cleanup_uploads = 1 if val("cleanup_uploads") in ("1", "true", "on", "yes") else 0
        deep_scan = 1 if val("deep_scan") in ("1", "true", "on", "yes") else 0
        if port != old_port:
            s = socket.socket()
            try:
                s.bind((bind_host(), port))
            except OSError:
                return self.send_json({"ok": False,
                                       "error": "端口 %d 已被占用，请换一个" % port}, 409)
            finally:
                s.close()
        new = {"image_root": root, "port": port, "cache_ttl": ttl, "theme": theme,
               "cleanup_uploads": cleanup_uploads, "deep_scan": deep_scan}
        try:
            save_config(new)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        _cache["ts"] = 0.0
        restart = port != old_port
        log("config saved: port=%d root=%s ttl=%d theme=%s restart=%s"
            % (port, root or "(default share)", ttl, theme, restart))
        if restart:
            schedule_execv()
        return self.send_json({
            "ok": True, "port": port,
            "image_root": root or detect_share(),
            "cache_ttl": ttl, "restart": restart,
            "message": "端口已修改，服务正在重启" if restart else "配置已保存并立即生效",
        })

    def handle_theme(self, form):
        theme = valid_theme((form.get("theme") or [""])[0].strip())
        cfg = load_config()
        cfg["theme"] = theme
        try:
            save_config(cfg)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "主题保存失败：%s" % exc}, 500)
        return self.send_json({"ok": True, "theme": theme})

    def _fetch_form(self, form):
        def val(key):
            return (form.get(key) or [""])[0].strip()
        raw = {key: val(key) for key in FETCH_DEFAULTS}
        # The API key is never echoed back into the page. An empty field means
        # "keep the stored one"; otherwise saving other settings would wipe it.
        if not raw.get("api_key"):
            raw["api_key"] = load_fetch_config().get("api_key", "")
        cfg, err = fetch_valid(raw)
        if cfg:
            apply_global_key(cfg)
        return cfg, err

    def handle_fetch_config(self, form):
        cfg, err = self._fetch_form(form)
        if err:
            return self.send_json({"ok": False, "error": err}, 400)
        try:
            save_fetch_config(cfg)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        return self.send_json({"ok": True})

    def handle_fetch_start(self, form):
        cfg, err = self._fetch_form(form)
        if err:
            return self.send_json({"ok": False, "error": err}, 400)
        with _fetch_lock:
            if _fetch_state["running"]:
                return self.send_json({"ok": False, "error": "已有采集任务在运行"}, 409)
        try:
            save_fetch_config(cfg)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        _cancel.clear()
        _fetch_set(running=True, phase="running", done=0, total=cfg["count"],
                   page=0, error="", started=time.time(), finished=0, log=[])
        threading.Thread(target=wh_collect, args=(cfg,), daemon=True).start()
        with _fetch_lock:
            snap = {k: list(v) if k == "log" else v for k, v in _fetch_state.items()}
        return self.send_json({"ok": True, "state": snap})

    def handle_fetch_stop(self):
        _cancel.set()
        with _fetch_lock:
            snap = {k: list(v) if k == "log" else v for k, v in _fetch_state.items()}
        return self.send_json({"ok": True, "state": snap})

    def _form_val(self, form, key):
        return (form.get(key) or [""])[0].strip()

    def handle_tasks_get(self):
        with _tasks_lock:
            items = [task_public(t) for t in _tasks]
        key_set = bool(load_fetch_config().get("api_key"))
        return self.send_json({"ok": True, "tasks": items,
                               "now": time.strftime("%H:%M"),
                               "weekday": str(time.localtime().tm_wday + 1),
                               "api_key_set": key_set, "sfw_only": not key_set})

    def handle_custom_api_save(self, form):
        def first(key):
            return (form.get(key) or [""])[0].strip()
        name = first("name")
        old = first("old")
        push_sec = None
        if "push_interval" in form:
            push_sec = parse_push_interval(first("push_interval"))
            if push_sec is None:
                return self.send_json(
                    {"ok": False, "error": "推送频率格式须为 时:分:秒（如 00:00:30）"}, 400)
        ok, err = custom_api_name_valid(name, old)
        if not ok:
            return self.send_json({"ok": False, "error": err}, 400)
        cats = categories()
        folders = []
        for raw in form.get("folders") or []:
            raw = (raw or "").strip()
            if not raw:
                continue
            real, _amb = resolve_category(raw, cats)
            if real is None:
                return self.send_json(
                    {"ok": False, "error": "文件夹不存在或不可读：%s" % raw}, 400)
            if real not in folders:
                folders.append(real)
        if len(folders) < 2:
            return self.send_json({"ok": False, "error": "请至少选择两个文件夹"}, 400)
        customs = load_custom_apis()
        keys = list(customs)
        if old and old != name:
            for key in keys[:]:
                if key == old or key.casefold() == old.casefold():
                    keys[keys.index(key)] = name   # 改名保持原位置
                    customs.pop(key, None)
                    break
        if name not in keys:
            keys.append(name)                      # 新建追加到末尾
        customs[name] = folders
        customs = {k: customs[k] for k in keys if k in customs}
        try:
            save_custom_apis(customs)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        try:
            tags = load_custom_api_tags()
            # 改名时先把旧标签迁到新名下，避免不传 tags 键导致标签丢失。
            carried = None
            if old and old != name:
                for key in list(tags):
                    if key == old or key.casefold() == old.casefold():
                        carried = tags.pop(key)
            if "tags" in form:
                # 只有 form 里确实带 tags 键才更新（前端清空时传 tags=）；
                # 旧客户端/直接调用没带该键时沿用迁移来的旧标签。
                tag = first("tags").replace("\n", " ").replace("\r", " ")[:128]
                if tag:
                    tags[name] = tag
                else:
                    tags.pop(name, None)
            elif carried:
                tags[name] = carried
            save_custom_api_tags(tags)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "标签写入失败：%s" % exc}, 500)
        try:
            ints = load_push_intervals()
            if old and old != name:
                oldkey = "ca:" + old.casefold()
                if oldkey in ints:
                    ints["ca:" + name.casefold()] = ints.pop(oldkey)
            if push_sec is not None:
                ints["ca:" + name.casefold()] = format_push_interval(push_sec)
            save_push_intervals(ints)
            with _push_lock:
                _push_state.clear()
        except OSError:
            pass
        log("custom api saved: %s -> %s" % (name, ", ".join(folders)))
        return self.send_json({"ok": True, "name": name, "folders": folders,
                               "count": len(custom_api_pool(name, cats)[0] or [])})

    def handle_custom_api_delete(self, form):
        name = (form.get("name") or [""])[0].strip()
        customs = load_custom_apis()
        hit = None
        for key in customs:
            if key == name or key.casefold() == name.casefold():
                hit = key
                break
        if hit is None:
            return self.send_json({"ok": False, "error": "接口不存在"}, 404)
        del customs[hit]
        try:
            save_custom_apis(customs)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        try:
            tags = load_custom_api_tags()
            for key in list(tags):
                if key == hit or key.casefold() == hit.casefold():
                    del tags[key]
            save_custom_api_tags(tags)
        except OSError:
            pass
        try:
            ints = load_push_intervals()
            dkey = "ca:" + hit.casefold()
            if dkey in ints:
                del ints[dkey]
                save_push_intervals(ints)
        except OSError:
            pass
        log("custom api deleted: %s" % hit)
        return self.send_json({"ok": True})

    def handle_custom_api_reorder(self, form):
        """按提交顺序重排聚合接口；顺序即 custom_apis.json 的键顺序。"""
        names = [n.strip() for n in (form.get("name") or []) if n.strip()]
        customs = load_custom_apis()
        if (len(names) != len(customs) or len(set(names)) != len(names)
                or set(names) != set(customs)):
            return self.send_json(
                {"ok": False, "error": "顺序列表与现有接口不一致，请刷新后重试"}, 400)
        ordered = {n: customs[n] for n in names}
        try:
            save_custom_apis(ordered)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "排序保存失败：%s" % exc}, 500)
        log("custom api reordered: %s" % ", ".join(names))
        return self.send_json({"ok": True, "order": names})

    def handle_api_key(self, form):
        """Global API Key. Blank means Wallhaven SFW-only (table rule)."""
        key = self._form_val(form, "api_key")
        fc = load_fetch_config()
        fc["api_key"] = key
        try:
            save_fetch_config(fc)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "写入失败：%s" % exc}, 500)
        with _tasks_lock:
            for t in _tasks:
                t["cfg"] = apply_global_key(t["cfg"])
        save_tasks()
        return self.send_json({
            "ok": True, "api_key_set": bool(key),
            "message": ("API Key 已保存，含 Sketchy / NSFW 的筛选会生效" if key
                        else "已清空 API Key，所有任务强制仅下载 SFW"),
        })

    def handle_push_intervals(self, form):
        """保存每个接口的推送频率；未出现的键保持原值。"""
        current = load_push_intervals()
        for key, vals in form.items():
            if not (key.startswith("auto:") or key.startswith("ca:")):
                continue
            prefix, _, api_name = key.partition(":")
            key = prefix + ":" + api_name.casefold()  # 与运行期查表口径一致
            raw = (vals or [""])[0].strip()
            sec = parse_push_interval(raw)
            if sec is None:
                return self.send_json(
                    {"ok": False, "error": "推送频率格式须为 时:分:秒（如 00:00:30）"}, 400)
            current[key] = format_push_interval(sec)
        try:
            save_push_intervals(current)
        except OSError as exc:
            return self.send_json({"ok": False, "error": "配置写入失败：%s" % exc}, 500)
        with _push_lock:
            _push_state.clear()
        log("push intervals saved: %d entries" % len(current))
        return self.send_json({"ok": True, "count": len(current)})

    def handle_tasks_save(self, form):
        tid = self._form_val(form, "id")
        name = self._form_val(form, "name")
        tm = valid_time(self._form_val(form, "time"))
        if not name:
            return self.send_json({"ok": False, "error": "任务名称不能为空"}, 400)
        if not tm:
            return self.send_json({"ok": False, "error": "执行时刻格式应为 HH:MM（00:00-23:59）"}, 400)
        kind = self._form_val(form, "type") or "fetch"
        if kind not in ("fetch", "compress"):
            kind = "fetch"
        if kind == "compress":
            raw = {k: self._form_val(form, k) for k in COMPRESS_DEFAULTS}
            cfg, err = compress_valid(raw)
        else:
            raw = {k: self._form_val(form, k) for k in FETCH_DEFAULTS}
            cfg, err = fetch_valid(raw)
            if not err:
                cfg = apply_global_key(cfg)   # global key; blank key -> SFW only
        if err:
            return self.send_json({"ok": False, "error": err}, 400)
        if "days" in form:
            days = valid_days(self._form_val(form, "days"))
        else:                            # legacy client sending only `loop`
            days = ("1234567" if self._form_val(form, "loop")
                    in ("1", "true", "on", "yes") else "")
        enabled = self._form_val(form, "enabled") in ("1", "true", "on", "yes")
        with _tasks_lock:
            if tid:
                t = next((x for x in _tasks if x["id"] == tid), None)
                if not t:
                    return self.send_json({"ok": False, "error": "任务不存在"}, 404)
                t.update(name=name, time=tm, days=days, cfg=cfg, enabled=enabled, type=kind)
            else:
                tid = new_task_id()
                _tasks.append({"id": tid, "type": kind, "name": name, "enabled": enabled,
                               "time": tm, "days": days, "last_run": "",
                               "last_status": "idle", "last_count": 0, "cfg": cfg})
                task_rt(tid)
        save_tasks()
        with _tasks_lock:
            t = next(x for x in _tasks if x["id"] == tid)
            return self.send_json({"ok": True, "task": task_public(t)})

    def handle_tasks_delete(self, form):
        tid = self._form_val(form, "id")
        with _tasks_lock:
            before = len(_tasks)
            _tasks[:] = [x for x in _tasks if x["id"] != tid]
            if len(_tasks) == before:
                return self.send_json({"ok": False, "error": "任务不存在"}, 404)
            _task_rt.pop(tid, None)
        save_tasks()
        return self.send_json({"ok": True})

    def handle_image_move(self, form):
        cat = self._form_val(form, "cat")
        target = self._form_val(form, "to")
        try:
            idx = int(self._form_val(form, "i") or "0")
        except ValueError:
            idx = 0
        ok, payload = move_preview_image(cat, idx, target)
        if not ok:
            return self.send_json(payload, 400)
        return self.send_json(payload)

    def handle_image_rotate(self, form):
        cat = self._form_val(form, "cat")
        try:
            idx = int(self._form_val(form, "i") or "0")
        except ValueError:
            idx = 0
        try:
            deg = int(self._form_val(form, "deg") or "0")
        except ValueError:
            deg = 0
        ok, payload = rotate_preview_image(cat, idx, deg)
        if not ok:
            return self.send_json(payload, 400)
        return self.send_json(payload)

    def handle_image_delete(self, form):
        cat = self._form_val(form, "cat")
        try:
            idx = int(self._form_val(form, "i") or "0")
        except ValueError:
            idx = 0
        ok, payload = delete_preview_image(cat, idx)
        if not ok:
            return self.send_json({"ok": False, "error": payload}, 400)
        return self.send_json(payload)

    def handle_image_delete_broken(self, form):
        cat = self._form_val(form, "cat")
        try:
            idx = int(self._form_val(form, "i") or "0")
        except ValueError:
            idx = 0
        ok, payload = delete_broken_preview(cat, idx)
        if not ok:
            return self.send_json({"ok": False, "error": payload}, 400)
        return self.send_json(payload)

    def handle_image_recollect(self, form):
        cat = self._form_val(form, "cat")
        try:
            idx = int(self._form_val(form, "i") or "0")
        except ValueError:
            idx = 0
        ok, payload = recollect_broken_preview(cat, idx)
        if not ok:
            return self.send_json({"ok": False, "error": payload}, 400)
        return self.send_json(payload)

    def handle_deep_scan_status(self):
        cfg = load_config()
        st = _DEEP_STATE
        return self.send_json({
            "ok": True, "enabled": bool(cfg.get("deep_scan")),
            "running": bool(st["running"]), "done": st["done"],
            "total": st["total"], "est": round(st["est"], 1),
            "broken": st["broken"], "error": st["error"],
            "result": st["result"]})

    def handle_image_magician(self, form):
        cat = self._form_val(form, "cat")
        if any_task_running():
            return self.send_json(
                {"ok": False, "error": "有采集/压缩任务正在运行，请等任务结束后再执行魔术师"},
                409)
        # 顺序定稿：先补齐索引（file_no_record），再跑 sweep。
        # 补齐函数已跳过移动候选，故不会干扰 sweep 的移动/删除判定。
        ok0, synced = sync_file_records()
        if not ok0:
            return self.send_json({"ok": False, "error": synced}, 400)
        ok, payload = sweep_missing_blacklist()
        if not ok:
            return self.send_json({"ok": False, "error": payload}, 400)
        payload["records_added"] = synced.get("records_added", 0)
        payload["sync_detail"] = synced.get("detail", {})
        sweep_records = payload.get("records_removed", 0)
        # 第二步：全局删除所有分类和备份目录里 ID 已进黑名单的采集图
        ok2, purged = purge_blacklisted_everywhere(cat)
        if not ok2:
            return self.send_json({"ok": False, "error": purged}, 400)
        payload.update(purged)
        payload["records_removed"] = sweep_records + purged.get("records_removed", 0)
        # 第三步：深度扫描可能耗时很久，转后台；关闭时仍是同步快速扫
        if _deep_enabled():
            payload["deep_pending"] = _deep_purge_async(cat)
            if not payload["deep_pending"]:
                payload["deep_busy"] = True
        else:
            ok3, broken = purge_broken_images(cat, deep=False)
            if ok3:
                payload.update(broken)
                payload["records_removed"] += broken.get("bad_records", 0)
        return self.send_json(payload)

    def handle_tasks_toggle(self, form):
        tid = self._form_val(form, "id")
        with _tasks_lock:
            t = next((x for x in _tasks if x["id"] == tid), None)
            if not t:
                return self.send_json({"ok": False, "error": "任务不存在"}, 404)
            t["enabled"] = not t["enabled"]
            enabled = t["enabled"]
        save_tasks()
        return self.send_json({"ok": True, "enabled": enabled})

    def handle_tasks_run(self, form):
        tid = self._form_val(form, "id")
        with _tasks_lock:
            t = next((x for x in _tasks if x["id"] == tid), None)
            if not t:
                return self.send_json({"ok": False, "error": "任务不存在"}, 404)
            rt = task_rt(tid)
            busy = rt["running"]
        if busy:
            return self.send_json({"ok": False, "error": "该任务正在运行"}, 409)
        _task_queue.put((tid, False))
        return self.send_json({"ok": True})

    def handle_tasks_stop(self, form):
        tid = self._form_val(form, "id")
        with _tasks_lock:
            rt = _task_rt.get(tid)
            if not rt or not rt["running"]:
                return self.send_json({"ok": False, "error": "该任务未在运行"}, 409)
            already_stopping = rt.get("phase") == "stopping"
            rt["cancel"].set()
            if not already_stopping:
                rt["phase"] = "stopping"
                rt["log"].append("已请求停止，正在中断当前操作…")
                if len(rt["log"]) > 80:
                    del rt["log"][:len(rt["log"]) - 80]
            resp = rt.get("_resp")          # active blocking read, if any
            proc = rt.get("_proc")          # active ffmpeg / ffprobe, if any
        # Closing the socket makes a stalled resp.read() return immediately;
        # wh_request's chunk loop then sees the cancel flag and raises.
        if resp is not None:
            try:
                resp.close()
            except Exception:
                pass
        # Terminating the running image tool makes a stalled communicate()
        # return; _run_tool then sees the cancel flag and raises. The work
        # file lives in tmpdir and is removed in compress_images' finally,
        # so no partially-written image reaches the destination.
        if proc is not None:
            try:
                proc.terminate()
            except Exception:
                pass
        return self.send_json({"ok": True})

    def handle_tasks_status(self, form):
        tid = self._form_val(form, "id")
        with _tasks_lock:
            t = next((x for x in _tasks if x["id"] == tid), None)
            if not t:
                return self.send_json({"ok": False, "error": "任务不存在"}, 404)
            return self.send_json({"ok": True, "task": task_public(t)})

    def handle_reload(self):
        cfg = load_config()
        if cfg["port"] != BOUND_PORT:
            s = socket.socket()
            try:
                s.bind((bind_host(), cfg["port"]))
            except OSError:
                return self.send_json({"ok": False,
                                       "error": "端口 %d 已被占用" % cfg["port"]}, 409)
            finally:
                s.close()
            _cache["ts"] = 0.0
            schedule_execv()
            return self.send_json({"ok": True, "restart": True, "port": cfg["port"]})
        _cache["ts"] = 0.0
        return self.send_json({"ok": True, "restart": False, "port": BOUND_PORT})

    def route(self, path, base):
        cfg = load_config()
        if path == "/_favicon":
            return self.favicon_icon()
        if path == "/_brand":
            return self.brand_icon()
        if path == "/_icon":
            return self.icon()
        if path == "/_health":
            resp = {"ok": True, "app": APPNAME, "version": VERSION,
                    "port": cfg["port"], "gateway": GATEWAY_READY,
                    "gateway_prefix": GATEWAY_PREFIX}
            if self._is_gateway():   # 已登录的网关管理端才返回路径信息
                resp["image_root"] = cfg["image_root"]
                resp["root_readable"] = root_status(cfg)["readable"]
            return self.send_json(resp)
        if path == "/_apis":
            cats = categories()
            return self.send_json({
                "port": cfg["port"], "root": cfg["image_root"],
                "root_readable": root_status(cfg)["readable"],
                "apis": {("/" + n if n else "/"): len(cats[n]) for n in sorted(cats)},
                "total": sum(len(v) for v in cats.values()),
                "case_insensitive": True,
                "unreadable": {("/" + n): e for n, e in _scan_errors.items() if n},
                "root_error": _scan_errors.get("", ""),
            })
        if path == "/_custom_apis":
            cats = categories()
            out = []
            tag_map = load_custom_api_tags()
            for name in load_custom_apis():
                pool, folders = custom_api_pool(name, cats)
                out.append({"name": name, "folders": folders or [],
                            "tags": tag_map.get(name, ""),
                            "count": len(pool or [])})
            return self.send_json({"ok": True, "apis": out,
                                   "categories": sorted(n for n in cats if n),
                                   "intervals": load_push_intervals()})
        if path == "/_consistency":
            return self.send_json(consistency_check())
        if path == "/_deep_scan/status":
            return self.handle_deep_scan_status()
        if path == "/_preview_label":
            q = parse_qs(urlparse(self.path).query)
            cat = q.get("cat", [""])[0]
            try:
                idx = int(q.get("i", ["0"])[0])
            except (ValueError, IndexError):
                idx = 0
            return self.send_json({"ok": True, "label": preview_image_label(cat, idx),
                                   "broken": preview_image_broken(cat, idx),
                                   "total": len(preview_ordered(cat)[0])})
        if path == "/_preview_info":
            q = parse_qs(urlparse(self.path).query)
            cat = q.get("cat", [""])[0]
            try:
                idx = int(q.get("i", ["0"])[0])
            except (ValueError, IndexError):
                idx = 0
            return self.send_json(preview_image_info(cat, idx))
        if path == "/_config":
            return self.send_json({"ok": False, "error": "Use POST."}, 405)
        if path == "/_tasks":
            return self.handle_tasks_get()
        if path == "/_fetch_status":
            with _fetch_lock:
                snap = {k: (list(v) if k == "log" else v)
                        for k, v in _fetch_state.items()}
            snap["ok"] = True
            return self.send_json(snap)
        if path == "/" or path == "/index.html":
            return self._send(200, index_page(self.headers.get("Host", ""), cfg, base),
                              "text/html; charset=utf-8")
        name = path.lstrip("/")
        if not SAFE_NAME.match(name) or ".." in name or name.startswith("."):
            return self.send_text("Bad category name.", 400)
        cats = categories()
        canonical, ambiguous = resolve_category(name, cats)
        if ambiguous:
            return self.send_text(
                "Ambiguous API '%s'. Folders differ only by case, use an exact name: %s"
                % (name, ", ".join(sorted(ambiguous))), 409)
        if canonical is None:
            pool, _folders = custom_api_pool(name, cats)
            if pool is None:
                return self.send_text(
                    "Unknown API '%s'. Available: %s (API names are case-insensitive)"
                    % (name, ", ".join(sorted(n for n in cats if n)) or "(none)"), 404)
            if not pool:
                return self.send_text("No images found in this API.", 404)
            ordered = sorted(pool, key=lambda p: (_mtime_of(p), p), reverse=True)
            query = parse_qs(urlparse(self.path).query)
            order = query.get("order", [""])[0]
            if order == "seq":
                tok = query.get("t", [""])[0]
                if not SAFE_SEQ_TOKEN.match(tok or ""):
                    tok = SEQ_DEFAULT
                _pk = self.push_client_key(query, "seq")
                _rc = self.client_address[0] if self.client_address else "?"
                _ok, _retry = rate_allow(_rc)
                if not _ok:
                    return self.send_rate_limited(_retry)
                _hit = self.push_check(name, True, _pk)
                if _hit is not None:
                    rate_refund(_rc)
                    return self.send_image(_hit)
                with _seq_lock:
                    cursors = load_seq_cursors()
                    meta = load_seq_meta()
                    now = time.time()
                    if tok != SEQ_DEFAULT and tok not in cursors:
                        created = seq_token_created(tok)
                        if created is not None and now - created > SEQ_FIRST_USE_TTL_H * 3600:
                            return self.send_text(
                                "链接已过期（生成后 48 小时内未使用），请重新复制顺序图 API 地址。", 410)
                    purge_stale_seq_tokens(cursors, meta, now)
                    meta[tok] = now
                    save_seq_meta(meta)
                    client = cursors.get(tok)
                    if not isinstance(client, dict):
                        client = {}
                    key = "custom:" + name.casefold()
                    idx = client.get(key, 0) % len(ordered)
                    client[key] = idx + 1
                    cursors[tok] = client
                    save_seq_cursors(cursors)
                self.push_record(name, True, _pk, ordered[idx])
                return self.send_image(ordered[idx])
            if order == "recent":
                try:
                    idx = int(query.get("i", ["0"])[0])
                except (ValueError, IndexError):
                    idx = 0
                return self.send_image(ordered[idx % len(ordered)])
            _pk = self.push_client_key(query, "random")
            _rc = self.client_address[0] if self.client_address else "?"
            _ok, _retry = rate_allow(_rc)
            if not _ok:
                return self.send_rate_limited(_retry)
            _hit = self.push_check(name, True, _pk)
            if _hit is not None:
                rate_refund(_rc)
                return self.send_image(_hit)
            _chosen = random.choice(pool)
            self.push_record(name, True, _pk, _chosen)
            return self.send_image(_chosen)
        if not cats[canonical]:
            err = _scan_errors.get(canonical)
            if err:
                return self.send_text(
                    "Category directory is not readable (%s). For a subfolder, use "
                    "fnOS File Manager > Details > Permissions > Advanced to enable "
                    "inheritance; the app permission list only covers top-level shares." % err, 403)
            return self.send_text("No images found in this category.", 404)
        # Preview wants newest-downloaded first, walked in order; the plain URL
        # (used by copy-link and third parties) stays random. order=recent&i=N
        # selects the N-th item sorted by file mtime descending.
        query = parse_qs(urlparse(self.path).query)
        order = query.get("order", [""])[0]
        if order in ("recent", "seq"):
            def _mtime(p):
                try:
                    return os.path.getmtime(p)
                except OSError:
                    return 0.0
            ordered = sorted(cats[canonical], key=lambda p: (_mtime(p), p), reverse=True)
            if order == "seq":
                # Per-device server-side cursor: each token keeps its own place,
                # so two rotators never advance each other. A missing/invalid
                # token falls back to __default__ (legacy no-token behavior).
                tok = query.get("t", [""])[0]
                if not SAFE_SEQ_TOKEN.match(tok or ""):
                    tok = SEQ_DEFAULT
                _pk = self.push_client_key(query, "seq")
                _rc = self.client_address[0] if self.client_address else "?"
                _ok, _retry = rate_allow(_rc)
                if not _ok:
                    return self.send_rate_limited(_retry)
                _hit = self.push_check(canonical, False, _pk)
                if _hit is not None:
                    rate_refund(_rc)
                    return self.send_image(_hit)
                with _seq_lock:
                    cursors = load_seq_cursors()
                    meta = load_seq_meta()
                    now = time.time()
                    # 新链接生成后 48 小时内从未被请求过则失效（不再激活）
                    if tok != SEQ_DEFAULT and tok not in cursors:
                        created = seq_token_created(tok)
                        if created is not None and now - created > SEQ_FIRST_USE_TTL_H * 3600:
                            return self.send_text(
                                "链接已过期（生成后 48 小时内未使用），请重新复制顺序图 API 地址。", 410)
                    # 撤销连续 30 天无活动的 token，避免无效 token 堆积
                    purge_stale_seq_tokens(cursors, meta, now)
                    meta[tok] = now
                    save_seq_meta(meta)
                    client = cursors.get(tok)
                    if not isinstance(client, dict):
                        client = {}
                    key = canonical.lower()
                    idx = client.get(key, 0) % len(ordered)
                    client[key] = idx + 1
                    cursors[tok] = client
                    save_seq_cursors(cursors)
                self.push_record(canonical, False, _pk, ordered[idx])
                return self.send_image(ordered[idx])
            try:
                idx = int(query.get("i", ["0"])[0])
            except (ValueError, IndexError):
                idx = 0
            return self.send_image(ordered[idx % len(ordered)])
        _pk = self.push_client_key(query, "random")
        _rc = self.client_address[0] if self.client_address else "?"
        _ok, _retry = rate_allow(_rc)
        if not _ok:
            return self.send_rate_limited(_retry)
        _hit = self.push_check(canonical, False, _pk)
        if _hit is not None:
            rate_refund(_rc)
            return self.send_image(_hit)
        _chosen = random.choice(cats[canonical])
        self.push_record(canonical, False, _pk, _chosen)
        return self.send_image(_chosen)

    def do_GET(self):
        try:
            base, path = self.split_path()
            if self._direct_denied(path):
                return self.send_json({"ok": False,
                                       "error": "管理接口仅可通过飞牛应用入口访问"}, 403)
            self.route(path, base)
        except Exception as exc:
            log("ERROR %s: %s" % (self.path, exc))
            self.send_text("Internal error.", 500)

    def do_HEAD(self):
        self.do_GET()

    def do_POST(self):
        try:
            length = int(self.headers.get("Content-Length") or 0)
            raw = self.rfile.read(length).decode("utf-8") if length > 0 else ""
        except (ValueError, UnicodeDecodeError):
            raw = ""
        form = parse_qs(raw, keep_blank_values=True)
        _, path = self.split_path()
        if self._direct_denied(path):
            return self.send_json({"ok": False,
                                   "error": "管理接口仅可通过飞牛应用入口访问"}, 403)
        try:
            if path == "/_config":
                return self.handle_config(form)
            if path == "/_theme":
                return self.handle_theme(form)
            if path == "/_api_key":
                return self.handle_api_key(form)
            if path == "/_reload":
                return self.handle_reload()
            if path == "/_image/delete":
                return self.handle_image_delete(form)
            if path == "/_image/delete_broken":
                return self.handle_image_delete_broken(form)
            if path == "/_image/recollect":
                return self.handle_image_recollect(form)
            if path == "/_image/rotate":
                return self.handle_image_rotate(form)
            if path == "/_image/move":
                return self.handle_image_move(form)
            if path == "/_image/magician":
                return self.handle_image_magician(form)
            if path == "/_custom_apis/save":
                return self.handle_custom_api_save(form)
            if path == "/_custom_apis/delete":
                return self.handle_custom_api_delete(form)
            if path == "/_custom_apis/reorder":
                return self.handle_custom_api_reorder(form)
            if path == "/_push_intervals":
                return self.handle_push_intervals(form)
            if path == "/_tasks/save":
                return self.handle_tasks_save(form)
            if path == "/_tasks/delete":
                return self.handle_tasks_delete(form)
            if path == "/_tasks/toggle":
                return self.handle_tasks_toggle(form)
            if path == "/_tasks/run":
                return self.handle_tasks_run(form)
            if path == "/_tasks/stop":
                return self.handle_tasks_stop(form)
            if path == "/_tasks/status":
                return self.handle_tasks_status(form)
            if path == "/_fetch_start":
                return self.handle_fetch_start(form)
            if path == "/_fetch_stop":
                return self.handle_fetch_stop()
            if path == "/_fetch_config":
                return self.handle_fetch_config(form)
            return self.send_text("Not found.", 404)
        except Exception as exc:
            log("ERROR POST %s: %s" % (path, exc))
            return self.send_text("Internal error.", 500)


if hasattr(socket, "AF_UNIX") and hasattr(socketserver, "UnixStreamServer"):
    class UnixHTTPServer(socketserver.ThreadingMixIn, socketserver.UnixStreamServer):
        """HTTP over the fnOS gateway Unix socket."""
        daemon_threads = True
        allow_reuse_address = True

        def get_request(self):
            conn, _ = super().get_request()
            return conn, ("unix", 0)
else:                                     # e.g. local development on Windows
    UnixHTTPServer = None


def start_gateway():
    global GATEWAY_READY
    if UnixHTTPServer is None:
        log("gateway skipped: AF_UNIX unavailable")
        return None
    try:
        if os.path.lexists(SOCKET_PATH):
            os.unlink(SOCKET_PATH)
        srv = UnixHTTPServer(SOCKET_PATH, Handler)
        try:
            os.chmod(SOCKET_PATH, 0o666)   # nginx / app-center gateway must connect
        except OSError:
            pass
        GATEWAY_READY = True
        log("gateway socket ready: %s" % SOCKET_PATH)
        return srv
    except OSError as exc:
        log("gateway socket failed: %s" % exc)
        return None


def bind_host():
    """商店合规：不监听 0.0.0.0。优先 RANPIX_BIND_HOST，其次本机 LAN IP，最后回环。
    仅用于对外 TCP 端口；飞牛统一网关走 Unix Socket，不在此列。"""
    explicit = os.environ.get("RANPIX_BIND_HOST", "").strip()
    if explicit and explicit not in ("0.0.0.0", "*"):
        return explicit
    ip = "127.0.0.1"
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        try:
            s.connect(("8.8.8.8", 80))
            candidate = s.getsockname()[0]
            if candidate and candidate != "0.0.0.0" and not candidate.startswith("127."):
                ip = candidate
        finally:
            s.close()
    except OSError:
        pass
    return ip


def main():
    global BOUND_PORT
    cfg = load_config()
    BOUND_PORT = cfg["port"]
    st = root_status(cfg)
    log("starting RanPix v%s port=%s root=%s readable=%s py=%s"
        % (VERSION, cfg["port"], cfg["image_root"], st["readable"], sys.version.split()[0]))
    start_tasks()
    tcp = ThreadingHTTPServer((bind_host(), cfg["port"]), Handler)
    tcp.daemon_threads = True
    unix = start_gateway()
    if unix:
        threading.Thread(target=unix.serve_forever,
                         kwargs={"poll_interval": 0.5}, daemon=True).start()
    try:
        tcp.serve_forever(poll_interval=0.5)
    except KeyboardInterrupt:
        pass
    finally:
        _sched_stop.set()
        _cancel.set()
        tcp.server_close()
        if unix:
            unix.server_close()
            try:
                os.unlink(SOCKET_PATH)
            except OSError:
                pass
        log("stopped")


if __name__ == "__main__":
    main()
