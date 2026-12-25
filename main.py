import asyncio

try:
    asyncio.get_event_loop()
except RuntimeError:
    asyncio.set_event_loop(asyncio.new_event_loop())

import html
import json
import logging
import os
import random
import re
import string
import sys
import threading
import time
from dataclasses import dataclass
from datetime import datetime

try:
    from pymongo import MongoClient
except ImportError:
    MongoClient = None

try:
    from flask import Flask, render_template_string
except ImportError:
    Flask = None
    render_template_string = None

try:
    import requests
except ImportError:
    requests = None
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

from pyrogram import Client, filters
from pyrogram.enums import ChatMemberStatus, ChatMembersFilter, ChatType, MessageServiceType, ParseMode
from pyrogram.errors import RPCError
from pyrogram.types import (
    CallbackQuery,
    ChatMemberUpdated,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputMediaAnimation,
    InputMediaAudio,
    InputMediaDocument,
    InputMediaPhoto,
    InputMediaVideo,
    Message,
)

logging.basicConfig(
    format="%(asctime)s - %(levelname)s - %(message)s",
    level=logging.INFO,
)
logger = logging.getLogger("pyrogram_channel_id_bot")

# ============================================================
# Top-Level Mode Switches (ON = True / OFF = False)
# ============================================================
USE_LOCAL_JSON_DATA = False       # True = Local JSON ON (MongoDB optional), False = Local JSON OFF (MongoDB required)
USE_CONFIG_JSON_MODE = False      # True = config.json mode, False = ENV mode (Render/Koyeb + Flask + Ping)
COLLECTION_NAME = "bot_data_store"

BASE_DIR = Path.cwd()
CONFIG_FILE = BASE_DIR / "config.json"
DATA_FILE = BASE_DIR / "data_store.json"
DATA_FILE_2 = BASE_DIR / "data_store_2.json"
FILTER_FILE = BASE_DIR / "filter_data.json"
ADMIN_POWER_FILE = BASE_DIR / "admin_power.json"
USERS_FILE = BASE_DIR / "users_data.json"

# MongoDB runtime state
MONGO_CLIENT = None
MONGO_COL = None
MONGO_CONNECTED: bool = False
MONGO_CONNECT_ERROR: Optional[str] = None
MONGO_CACHE_DATA: Optional[dict] = None
MONGO_CACHE_DATA_2: Optional[dict] = None
MONGO_CACHE_FILTER: Optional[dict] = None
MONGO_CACHE_AP: Optional[dict] = None
MONGO_CACHE_USERS: Optional[List[int]] = None
AP_SYNC_CONFLICT: Optional[dict] = None

FILTER_PER_PAGE = 10
EDIT_PER_PAGE = 30
TEMP_ID_TTL_SECONDS = 60.0
MIN_ID_LEN = 4
SEP_LINE = "<---------->"


# ============================================================
# Safe JSON Helpers
# ============================================================
def _backup_corrupt_file(path: Path) -> None:
    try:
        if path.exists():
            bak_path = path.with_suffix(path.suffix + ".bak")
            if not bak_path.exists():
                bak_path.write_bytes(path.read_bytes())
    except Exception as e:
        logger.warning("Failed to create backup file (%s): %s", path.name, e)


def _atomic_write_json(path: Path, payload: object) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp_path = path.with_name(f".{path.name}.{os.getpid()}.tmp")
    content = json.dumps(payload, separators=(",", ":"), ensure_ascii=False)
    tmp_path.write_text(content, encoding="utf-8")
    os.replace(tmp_path, path)


def _normalize_digits(s: str) -> str:
    bn_to_en = str.maketrans("০১২৩৪৫৬৭৮৯", "0123456789")
    return s.translate(bn_to_en)


def _parse_channel_id(raw: object) -> Optional[int]:
    if raw is None:
        return None
    s = _normalize_digits(str(raw)).strip()
    if not s or s.lower() in ("none", "0", "-"):
        return None
    if s.startswith("+") or s.startswith("-"):
        sign = -1 if s.startswith("-") else 1
        digits = s[1:].strip()
        if digits.isdigit():
            val = sign * int(digits)
            if val > 0 and len(digits) >= 10:
                return -int(f"100{digits}")
            return val
        return None
    if s.isdigit():
        val = int(s)
        if len(s) >= 10:
            return -int(f"100{s}")
        return val
    return None


def _is_url_target(val: Optional[str]) -> bool:
    if not val:
        return False
    v = val.strip().lower()
    return (
        v.startswith("http://")
        or v.startswith("https://")
        or v.startswith("t.me/")
        or v.startswith("telegram.me/")
    )


def _normalize_url(val: str) -> str:
    v = val.strip()
    if v.lower().startswith("t.me/") or v.lower().startswith("telegram.me/"):
        return f"https://{v}"
    return v


def _format_user_identity(user: Optional[object]) -> Tuple[str, str, str]:
    if not user:
        return "N/A", "Unknown", "0"
    uid = str(getattr(user, "id", "0"))
    first = (getattr(user, "first_name", "") or "").strip()
    last = (getattr(user, "last_name", "") or "").strip()
    full_name = f"{first} {last}".strip() or "No Name"
    uname = getattr(user, "username", None)
    uname_str = f"@{uname}" if uname else "No Username"
    return uname_str, full_name, uid


# ============================================================
# Shortest Possible Unique ID Generator (>= 4 chars, Letter + Digit)
# ============================================================
_ALNUM_POOL = string.ascii_letters + string.digits
_MIN_ID_CURSOR: Dict[int, int] = {}


def _nth_alnum_candidate(length: int, index: int) -> Optional[str]:
    base = len(_ALNUM_POOL)
    total = base**length
    if index < 0 or index >= total:
        return None
    chars: List[str] = []
    n = index
    for _ in range(length):
        chars.append(_ALNUM_POOL[n % base])
        n //= base
    chars.reverse()
    return "".join(chars)


def get_channel_slot_for_id(uid: Optional[str]) -> int:
    s = str(uid or "").strip()
    if s.startswith("2"):
        return 2
    return 1


def generate_unique_id_for_channel(slot: int, existing_ids: Set[str]) -> str:
    blocked = {x.strip() for x in existing_ids if isinstance(x, str) and x.strip()}
    length = MIN_ID_LEN
    if slot == 2:
        # Strictly starts with '2', followed by alnum containing at least one letter (e.g. 2aaa)
        while True:
            tail_len = length - 1
            base = len(_ALNUM_POOL)
            total = base**tail_len
            start_idx = _MIN_ID_CURSOR.get(100 + length, 0) % total
            for offset in range(total):
                tail = _nth_alnum_candidate(tail_len, (start_idx + offset) % total)
                if not tail:
                    continue
                cand = "2" + tail
                if cand in blocked:
                    continue
                if not any(ch.isalpha() for ch in tail):
                    continue
                _MIN_ID_CURSOR[100 + length] = (start_idx + offset + 1) % total
                return cand
            length += 1
    else:
        # Channel 1: first character MUST be a letter (NOT a number), includes at least one digit (e.g. aaa1)
        while True:
            base = len(_ALNUM_POOL)
            total = base**length
            start_idx = _MIN_ID_CURSOR.get(length, 0) % total
            for offset in range(total):
                cand = _nth_alnum_candidate(length, (start_idx + offset) % total)
                if not cand or cand in blocked or cand.isdigit():
                    continue
                if not cand[0].isalpha():
                    continue
                if not any(ch.isdigit() for ch in cand):
                    continue
                _MIN_ID_CURSOR[length] = (start_idx + offset + 1) % total
                return cand
            length += 1


def is_valid_custom_id_for_slot(raw_id: str, slot: int) -> Tuple[bool, str]:
    s = raw_id.strip()
    if len(s) < MIN_ID_LEN:
        return (
            False,
            f"⚠️ ID must be at least {MIN_ID_LEN} characters long. Try again:",
        )
    if not s.isalnum():
        return (
            False,
            "⚠️ ID can only contain letters and numbers (no spaces/symbols). Try again:",
        )
    if s.isdigit():
        return (
            False,
            "⚠️ Pure numbers are used for temporary links. Include letters too:",
        )
    if slot == 2:
        if not s.startswith("2"):
            return (
                False,
                "⚠️ Channel 02 ID MUST start with '2' (e.g. 2aaa, 2Ab1). Try again:",
            )
        if not any(ch.isalpha() for ch in s[1:]):
            return (
                False,
                "⚠️ Channel 02 ID must contain letters after '2' (e.g. 2aaa). Try again:",
            )
        return True, ""
    else:
        if s[0].isdigit():
            return (
                False,
                "⚠️ Channel 01 ID cannot start with a number (e.g. aaa1, Ab12). Try again:",
            )
        if not any(ch.isalpha() for ch in s):
            return (
                False,
                "⚠️ ID must contain letters. Try again:",
            )
        return True, ""


def generate_shortest_unique_id(
    existing_ids: Set[str], require_digit: bool = True
) -> str:
    blocked = {x.strip() for x in existing_ids if isinstance(x, str) and x.strip()}
    length = MIN_ID_LEN
    while True:
        base = len(_ALNUM_POOL)
        total = base**length
        start_idx = _MIN_ID_CURSOR.get(length, 0) % total

        for offset in range(total):
            cand = _nth_alnum_candidate(length, (start_idx + offset) % total)
            if not cand or cand in blocked or cand.isdigit():
                continue
            has_alpha = any(ch.isalpha() for ch in cand)
            has_num = any(ch.isdigit() for ch in cand)
            if not has_alpha:
                continue
            if require_digit and not has_num:
                continue
            _MIN_ID_CURSOR[length] = (start_idx + offset + 1) % total
            return cand

        length += 1


def is_valid_custom_id_input(raw_id: str) -> Tuple[bool, str]:
    s = raw_id.strip()
    if len(s) < MIN_ID_LEN:
        return (
            False,
            f"⚠️ ID must be at least {MIN_ID_LEN} characters long. Try again:",
        )
    if not s.isalnum():
        return (
            False,
            "⚠️ ID can only contain letters and numbers (no spaces/symbols). Try again:",
        )
    if s.isdigit():
        return (
            False,
            "⚠️ Pure numbers are used for temporary links. Include at least one letter (e.g. a1b2 or Abcd):",
        )
    if not any(ch.isalpha() for ch in s):
        return (
            False,
            "⚠️ ID must contain letters. Try again:",
        )
    return True, ""


# ============================================================
# Config & Channel Record Store
# ============================================================
def load_or_create_config() -> dict:
    config_data: dict = {}
    if CONFIG_FILE.exists():
        try:
            raw = CONFIG_FILE.read_text(encoding="utf-8").strip()
            if raw:
                parsed = json.loads(raw)
                if isinstance(parsed, dict):
                    config_data = parsed
        except Exception as e:
            logger.warning("Failed to read config.json: %s", e)
            config_data = {}

    if not USE_CONFIG_JSON_MODE:
        env_allowed_raw = os.environ.get("ALLOWED_USERS", "").strip()
        env_allowed: List[int] = [
            int(p.strip())
            for p in re.split(r"[\s,;]+", env_allowed_raw)
            if p.strip().isdigit()
        ]
        env_api_id = os.environ.get("API_ID", "").strip()
        env_config = {
            "bot_token": os.environ.get("BOT_TOKEN", "").strip(),
            "bot_token_2": os.environ.get("BOT_TOKEN_2", "").strip(),
            "channel_id": _parse_channel_id(os.environ.get("CHANNEL_ID")),
            "channel_id_2": _parse_channel_id(os.environ.get("CHANNEL_ID_2")),
            "log_channel_id": _parse_channel_id(os.environ.get("LOG_CHANNEL_ID")),
            "api_id": int(env_api_id) if env_api_id.isdigit() else 6,
            "api_hash": os.environ.get("API_HASH", "").strip()
            or "eb06d4abfb49dc3eeb1aeb98ae0f581e",
            "allowed_users": env_allowed,
            "mongo_uri": os.environ.get("MONGO_URI", "").strip(),
            "db_name": os.environ.get("DB_NAME", "").strip(),
        }
        return env_config

    token1 = str(config_data.get("bot_token") or "").strip()
    token2 = str(config_data.get("bot_token_2") or "").strip()
    ch_id = _parse_channel_id(config_data.get("channel_id"))
    log_ch_id = _parse_channel_id(config_data.get("log_channel_id"))
    mongo_uri = str(config_data.get("mongo_uri") or "").strip()
    db_name = str(config_data.get("db_name") or "").strip()

    need_save = False
    if not token1 or not token2 or ch_id is None:
        print("\n=== Pyrogram Dual Bot + Channel Setup ===")
    while not token1:
        token1 = input(
            "Enter BOT_TOKEN 1 (Control / Search / Filter Bot): "
        ).strip()
        if not token1:
            print("⚠️ BOT_TOKEN 1 cannot be empty.")
        else:
            config_data["bot_token"] = token1
            need_save = True
    while not token2:
        token2 = input("Enter BOT_TOKEN 2 (Forwarder Bot): ").strip()
        if not token2:
            print("⚠️ BOT_TOKEN 2 cannot be empty.")
        else:
            config_data["bot_token_2"] = token2
            need_save = True
    while ch_id is None:
        ch_raw = input(
            "Enter Private CHANNEL_ID (e.g. -1001234567890): "
        ).strip()
        ch_id = _parse_channel_id(ch_raw)
        if ch_id is None:
            print("⚠️ Please enter a valid CHANNEL_ID.")
        else:
            config_data["channel_id"] = ch_id
            need_save = True

    if config_data.get("channel_id") != ch_id:
        config_data["channel_id"] = ch_id
        need_save = True

    if "channel_id_2" not in config_data:
        ch2_raw = input(
            "Enter Private CHANNEL_ID_2 for data_store_2.json (press Enter to skip): "
        ).strip()
        config_data["channel_id_2"] = _parse_channel_id(ch2_raw)
        need_save = True

    if "log_channel_id" not in config_data:
        log_raw = input(
            "Enter LOG_CHANNEL_ID for non-allowed user logs (press Enter to skip): "
        ).strip()
        log_ch_id = _parse_channel_id(log_raw)
        config_data["log_channel_id"] = log_ch_id
        need_save = True

    if "api_id" not in config_data or not str(config_data.get("api_id") or "").strip():
        api_id_raw = input("Enter API_ID (press Enter for default): ").strip()
        config_data["api_id"] = int(api_id_raw) if api_id_raw.isdigit() else 6
        need_save = True

    if "api_hash" not in config_data or not str(config_data.get("api_hash") or "").strip():
        api_hash_raw = input("Enter API_HASH (press Enter for default): ").strip()
        config_data["api_hash"] = api_hash_raw or "eb06d4abfb49dc3eeb1aeb98ae0f581e"
        need_save = True

    existing_allowed = config_data.get("allowed_users")
    if not isinstance(existing_allowed, list) or not existing_allowed:
        allowed_raw = input(
            "Enter ALLOWED_USERS (comma-separated for multiple User IDs): "
        ).strip()
        config_data["allowed_users"] = [
            int(p.strip()) for p in allowed_raw.split(",") if p.strip().isdigit()
        ]
        need_save = True

    if "mongo_uri" not in config_data or (not USE_LOCAL_JSON_DATA and not mongo_uri):
        if USE_LOCAL_JSON_DATA:
            mongo_uri = input(
                "Enter MONGO_URI (press Enter to skip / use local JSON only): "
            ).strip()
        else:
            while not mongo_uri:
                mongo_uri = input("Enter MONGO_URI (required when local JSON is OFF): ").strip()
                if not mongo_uri:
                    print("⚠️ MONGO_URI cannot be empty when USE_LOCAL_JSON_DATA is False.")
        config_data["mongo_uri"] = mongo_uri
        need_save = True

    if "db_name" not in config_data or (not USE_LOCAL_JSON_DATA and not db_name):
        if USE_LOCAL_JSON_DATA:
            db_name = input(
                "Enter DB_NAME (press Enter to skip / use local JSON only): "
            ).strip()
        else:
            while not db_name:
                db_name = input("Enter DB_NAME (required when local JSON is OFF): ").strip()
                if not db_name:
                    print("⚠️ DB_NAME cannot be empty when USE_LOCAL_JSON_DATA is False.")
        config_data["db_name"] = db_name
        need_save = True

    if need_save:
        _atomic_write_json(CONFIG_FILE, config_data)
        print(f"✅ Configuration saved to {CONFIG_FILE.name}.\n")
    return config_data


def get_data_file_for_slot(slot: int) -> Path:
    return DATA_FILE_2 if slot == 2 else DATA_FILE


def get_mongo_key_for_slot(slot: int) -> str:
    return "data_store_2" if slot == 2 else "data_store"


def get_channel_id_for_slot(slot: int) -> Optional[int]:
    return CHANNEL_ID_2 if slot == 2 else CHANNEL_ID


def ensure_data_file(slot: int = 1) -> None:
    target = get_data_file_for_slot(slot)
    if not target.exists():
        _atomic_write_json(target, {"records": {}, "active_id": None})


def _clean_msg_ids_preserve_order(raw_ids: object) -> List[int]:
    if not isinstance(raw_ids, list):
        return []
    ordered: List[int] = []
    seen: Set[int] = set()
    for item in raw_ids:
        val: Optional[int] = None
        if isinstance(item, int) and item > 0:
            val = item
        elif isinstance(item, str) and item.strip().isdigit():
            parsed = int(item.strip())
            if parsed > 0:
                val = parsed
        if val is not None and val not in seen:
            seen.add(val)
            ordered.append(val)
    return ordered


def _normalize_entry(uid: str, raw: object) -> dict:
    if isinstance(raw, dict):
        name = str(raw.get("name") or raw.get("title") or uid).strip() or uid
        msg_ids = _clean_msg_ids_preserve_order(
            raw.get("message_ids") or raw.get("msg_ids") or []
        )
        return {"name": name, "message_ids": msg_ids}
    if isinstance(raw, list):
        return {"name": uid, "message_ids": _clean_msg_ids_preserve_order(raw)}
    return {"name": uid, "message_ids": []}


def _mongo_save_doc(doc_key: str, payload: dict) -> None:
    if not MONGO_CONNECTED or MONGO_COL is None:
        return
    try:
        MONGO_COL.replace_one({"_id": doc_key}, {"_id": doc_key, "data": payload}, upsert=True)
    except Exception as e:
        logger.warning("MongoDB write error (%s): %s", doc_key, e)


def _mongo_load_doc(doc_key: str) -> Optional[dict]:
    if not MONGO_CONNECTED or MONGO_COL is None:
        return None
    try:
        doc = MONGO_COL.find_one({"_id": doc_key})
        if isinstance(doc, dict) and isinstance(doc.get("data"), dict):
            return doc["data"]
    except Exception as e:
        logger.warning("MongoDB read error (%s): %s", doc_key, e)
    return None


def _merge_data_stores(local_d: dict, mongo_d: dict) -> Tuple[dict, bool]:
    l_recs = local_d.get("records") if isinstance(local_d.get("records"), dict) else {}
    m_recs = mongo_d.get("records") if isinstance(mongo_d.get("records"), dict) else {}
    merged: Dict[str, dict] = {}
    all_keys = list(l_recs.keys())
    for mk in m_recs.keys():
        if mk not in l_recs:
            all_keys.append(mk)
    for k in all_keys:
        if k in l_recs and k not in m_recs:
            merged[k] = _normalize_entry(k, l_recs[k])
        elif k in m_recs and k not in l_recs:
            merged[k] = _normalize_entry(k, m_recs[k])
        else:
            le = _normalize_entry(k, l_recs[k])
            me = _normalize_entry(k, m_recs[k])
            combined_ids = _clean_msg_ids_preserve_order(
                list(le.get("message_ids") or []) + list(me.get("message_ids") or [])
            )
            entry_out = {"name": le.get("name") or me.get("name") or k, "message_ids": combined_ids}
            merged[k] = entry_out
    active_id = local_d.get("active_id") or mongo_d.get("active_id")
    if active_id not in merged:
        active_id = None
    result = {"records": merged, "active_id": active_id}
    changed = (result != local_d) or (result != mongo_d)
    return result, changed


def _filter_node_identity(node: dict) -> Tuple[str, str, str]:
    uid = str(node.get("uid") or "").strip()
    if uid:
        return ("uid", uid, "")
    return ("ti", str(node.get("title") or "").strip(), str(node.get("id") or "").strip())


def _merge_filter_lists(local_f: dict, mongo_f: dict) -> Tuple[dict, bool]:
    l_list = local_f.get("b") if isinstance(local_f.get("b"), list) else []
    m_list = mongo_f.get("b") if isinstance(mongo_f.get("b"), list) else []
    merged: List[dict] = []
    seen: Set[Tuple[str, str, str]] = set()
    for item in l_list + m_list:
        c = _clean_filter_node(item)
        if not c:
            continue
        ident = _filter_node_identity(c)
        if ident not in seen:
            seen.add(ident)
            merged.append(c)
    result = {"b": merged}
    changed = (result != local_f) or (result != mongo_f)
    return result, changed


def init_mongodb_and_sync(mongo_uri: str, db_name: str) -> None:
    global MONGO_CLIENT, MONGO_COL, MONGO_CONNECTED, MONGO_CONNECT_ERROR
    global MONGO_CACHE_DATA, MONGO_CACHE_FILTER, MONGO_CACHE_AP, AP_SYNC_CONFLICT

    if not mongo_uri or not db_name:
        MONGO_CONNECTED = False
        MONGO_CONNECT_ERROR = "MONGO_URI or DB_NAME is not configured."
        if not USE_LOCAL_JSON_DATA:
            logger.error("USE_LOCAL_JSON_DATA is False and %s Exiting.", MONGO_CONNECT_ERROR)
            sys.exit(1)
        return

    if MongoClient is None:
        MONGO_CONNECTED = False
        MONGO_CONNECT_ERROR = "pymongo library is not installed."
        if not USE_LOCAL_JSON_DATA:
            logger.error("USE_LOCAL_JSON_DATA is False and %s Exiting.", MONGO_CONNECT_ERROR)
            sys.exit(1)
        return

    try:
        MONGO_CLIENT = MongoClient(mongo_uri, serverSelectionTimeoutMS=8000)
        MONGO_CLIENT.admin.command("ping")
        db = MONGO_CLIENT[db_name]
        MONGO_COL = db[COLLECTION_NAME]
        MONGO_CONNECTED = True
        MONGO_CONNECT_ERROR = None
        logger.info("Connected to MongoDB Atlas (db=%s, collection=%s)", db_name, COLLECTION_NAME)
    except Exception as e:
        MONGO_CONNECTED = False
        MONGO_CONNECT_ERROR = str(e)
        logger.warning("MongoDB connection failed: %s", e)
        if not USE_LOCAL_JSON_DATA:
            logger.error("USE_LOCAL_JSON_DATA is False and MongoDB connection failed. Exiting.")
            sys.exit(1)
        return

    if USE_LOCAL_JSON_DATA:
        # 1. Sync data_store.json non-destructively
        local_ds = _read_local_json_data_only()
        mongo_ds = _mongo_load_doc("data_store") or {"records": {}, "active_id": None}
        merged_ds, ds_changed = _merge_data_stores(local_ds, mongo_ds)
        if ds_changed:
            _atomic_write_json(DATA_FILE, merged_ds)
            _mongo_save_doc("data_store", merged_ds)
            logger.info("Synced data_store between local JSON and MongoDB (total records: %s).", len(merged_ds["records"]))

        # 1b. Sync data_store_2.json non-destructively
        ensure_data_file(2)
        try:
            raw_ds2 = DATA_FILE_2.read_text(encoding="utf-8").strip()
            local_ds2 = json.loads(raw_ds2) if raw_ds2 else {"records": {}, "active_id": None}
            if not isinstance(local_ds2, dict):
                local_ds2 = {"records": {}, "active_id": None}
        except Exception:
            local_ds2 = {"records": {}, "active_id": None}
        mongo_ds2 = _mongo_load_doc("data_store_2") or {"records": {}, "active_id": None}
        merged_ds2, ds2_changed = _merge_data_stores(local_ds2, mongo_ds2)
        if ds2_changed:
            _atomic_write_json(DATA_FILE_2, merged_ds2)
            _mongo_save_doc("data_store_2", merged_ds2)
            logger.info("Synced data_store_2 between local JSON and MongoDB (total records: %s).", len(merged_ds2["records"]))

        # 2. Sync filter_data.json non-destructively
        local_fl = _read_local_filter_data_only()
        mongo_fl = _mongo_load_doc("filter_data") or {"b": []}
        merged_fl, fl_changed = _merge_filter_lists(local_fl, mongo_fl)
        if fl_changed:
            _ensure_filter_uids(merged_fl["b"])
            _atomic_write_json(FILTER_FILE, merged_fl)
            _mongo_save_doc("filter_data", merged_fl)
            logger.info("Synced filter_data between local JSON and MongoDB (total root buttons: %s).", len(merged_fl["b"]))

        # 3. Compare admin_power.json vs MongoDB admin_power (ask allow user if mismatched)
        local_ap = _read_local_admin_power_only()
        mongo_ap = _mongo_load_doc("admin_power")
        if mongo_ap is None:
            if local_ap:
                _mongo_save_doc("admin_power", local_ap)
        elif not local_ap and mongo_ap:
            _atomic_write_json(ADMIN_POWER_FILE, mongo_ap)
        elif local_ap != mongo_ap:
            AP_SYNC_CONFLICT = {"local": local_ap, "mongo": mongo_ap}
            logger.info("Detected admin_power mismatch between local JSON and MongoDB; will ask allowed users.")
    else:
        # MongoDB-only mode: preload caches
        MONGO_CACHE_DATA = _mongo_load_doc("data_store") or {"records": {}, "active_id": None}
        MONGO_CACHE_DATA_2 = _mongo_load_doc("data_store_2") or {"records": {}, "active_id": None}
        MONGO_CACHE_FILTER = _mongo_load_doc("filter_data") or {"b": []}
        MONGO_CACHE_AP = _mongo_load_doc("admin_power") or {}


def _read_local_json_data_only() -> dict:
    ensure_data_file()
    try:
        raw = DATA_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {"records": {}, "active_id": None}
        parsed = json.loads(raw)
        if not isinstance(parsed, dict):
            return {"records": {}, "active_id": None}
        raw_recs = parsed.get("records")
        if not isinstance(raw_recs, dict):
            raw_recs = {}
        clean_recs: Dict[str, dict] = {}
        for k, v in raw_recs.items():
            uid = str(k).strip()
            if uid:
                clean_recs[uid] = _normalize_entry(uid, v)
        active_id = parsed.get("active_id")
        if isinstance(active_id, str):
            active_id = active_id.strip() or None
            if active_id and active_id not in clean_recs:
                active_id = None
        else:
            active_id = None
        return {"records": clean_recs, "active_id": active_id}
    except Exception as e:
        logger.error("Error reading data_store.json (file not reset): %s", e)
        _backup_corrupt_file(DATA_FILE)
        return {"records": {}, "active_id": None}


def _read_local_filter_data_only() -> dict:
    ensure_filter_file()
    try:
        raw = FILTER_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {"b": []}
        parsed = json.loads(raw)
        if isinstance(parsed, list):
            raw_list = parsed
        elif isinstance(parsed, dict):
            raw_list = parsed.get("b")
            if not isinstance(raw_list, list):
                raw_list = (
                    parsed.get("buttons")
                    if isinstance(parsed.get("buttons"), list)
                    else []
                )
        else:
            raw_list = []
        cleaned_list: List[dict] = []
        for item in raw_list:
            c_node = _clean_filter_node(item)
            if c_node:
                cleaned_list.append(c_node)
        if _ensure_filter_uids(cleaned_list):
            _atomic_write_json(FILTER_FILE, {"b": cleaned_list})
        return {"b": cleaned_list}
    except Exception as e:
        logger.error("Error reading filter_data.json (file not reset): %s", e)
        _backup_corrupt_file(FILTER_FILE)
        return {"b": []}


def _read_local_admin_power_only() -> dict:
    ensure_admin_power_file()
    try:
        raw = ADMIN_POWER_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {}
        parsed = json.loads(raw)
        return parsed if isinstance(parsed, dict) else {}
    except Exception as e:
        logger.error("Error reading admin_power.json (file not reset): %s", e)
        _backup_corrupt_file(ADMIN_POWER_FILE)
        return {}


def read_json_data_for_slot(slot: int = 1) -> dict:
    global MONGO_CACHE_DATA, MONGO_CACHE_DATA_2
    if slot == 2:
        if not USE_LOCAL_JSON_DATA:
            if MONGO_CACHE_DATA_2 is None:
                MONGO_CACHE_DATA_2 = _mongo_load_doc("data_store_2") or {"records": {}, "active_id": None}
            return json.loads(json.dumps(MONGO_CACHE_DATA_2))
        ensure_data_file(2)
        try:
            raw = DATA_FILE_2.read_text(encoding="utf-8").strip()
            if not raw:
                return {"records": {}, "active_id": None}
            parsed = json.loads(raw)
            if not isinstance(parsed, dict):
                return {"records": {}, "active_id": None}
            raw_recs = parsed.get("records")
            if not isinstance(raw_recs, dict):
                raw_recs = {}
            clean_recs: Dict[str, dict] = {}
            for k, v in raw_recs.items():
                uid = str(k).strip()
                if uid:
                    clean_recs[uid] = _normalize_entry(uid, v)
            active_id = parsed.get("active_id")
            if isinstance(active_id, str):
                active_id = active_id.strip() or None
                if active_id and active_id not in clean_recs:
                    active_id = None
            else:
                active_id = None
            return {"records": clean_recs, "active_id": active_id}
        except Exception as e:
            logger.error("Error reading data_store_2.json (file not reset): %s", e)
            _backup_corrupt_file(DATA_FILE_2)
            return {"records": {}, "active_id": None}
    return read_json_data()


def write_json_data_for_slot(data: dict, slot: int = 1) -> None:
    if slot != 2:
        write_json_data(data)
        return
    if not isinstance(data, dict):
        return
    raw_recs = data.get("records")
    clean_recs: Dict[str, dict] = {}
    if isinstance(raw_recs, dict):
        for k, v in raw_recs.items():
            uid = str(k).strip()
            if uid:
                clean_recs[uid] = _normalize_entry(uid, v)
    active_id = data.get("active_id")
    if not isinstance(active_id, str) or active_id.strip() not in clean_recs:
        active_id = None
    else:
        active_id = active_id.strip()
    payload = {"records": clean_recs, "active_id": active_id}
    global MONGO_CACHE_DATA_2
    if USE_LOCAL_JSON_DATA:
        _atomic_write_json(DATA_FILE_2, payload)
        _mongo_save_doc("data_store_2", payload)
    else:
        MONGO_CACHE_DATA_2 = payload
        _mongo_save_doc("data_store_2", payload)


def find_record_across_stores(uid: str) -> Tuple[Optional[int], Optional[dict], dict]:
    if not uid:
        return None, None, {"records": {}, "active_id": None}
    preferred = get_channel_slot_for_id(uid)
    d_pref = read_json_data_for_slot(preferred)
    if uid in d_pref.get("records", {}):
        return preferred, d_pref["records"][uid], d_pref
    other = 1 if preferred == 2 else 2
    d_other = read_json_data_for_slot(other)
    if uid in d_other.get("records", {}):
        return other, d_other["records"][uid], d_other
    return preferred, None, d_pref


def read_json_data() -> dict:
    global MONGO_CACHE_DATA
    if not USE_LOCAL_JSON_DATA:
        if MONGO_CACHE_DATA is None:
            MONGO_CACHE_DATA = _mongo_load_doc("data_store") or {"records": {}, "active_id": None}
        return json.loads(json.dumps(MONGO_CACHE_DATA))
    ensure_data_file(1)
    try:
        raw = DATA_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {"records": {}, "active_id": None}
        parsed = json.loads(raw)
        if not isinstance(parsed, dict):
            return {"records": {}, "active_id": None}

        raw_recs = parsed.get("records")
        if not isinstance(raw_recs, dict):
            raw_recs = {}

        clean_recs: Dict[str, dict] = {}
        for k, v in raw_recs.items():
            uid = str(k).strip()
            if uid:
                clean_recs[uid] = _normalize_entry(uid, v)

        active_id = parsed.get("active_id")
        if isinstance(active_id, str):
            active_id = active_id.strip() or None
            if active_id and active_id not in clean_recs:
                active_id = None
        else:
            active_id = None

        return {"records": clean_recs, "active_id": active_id}
    except Exception as e:
        logger.error("Error reading data_store.json (file not reset): %s", e)
        _backup_corrupt_file(DATA_FILE)
        return {"records": {}, "active_id": None}


def write_json_data(data: dict) -> None:
    if not isinstance(data, dict):
        return
    raw_recs = data.get("records")
    clean_recs: Dict[str, dict] = {}
    if isinstance(raw_recs, dict):
        for k, v in raw_recs.items():
            uid = str(k).strip()
            if uid:
                clean_recs[uid] = _normalize_entry(uid, v)
    active_id = data.get("active_id")
    if not isinstance(active_id, str) or active_id.strip() not in clean_recs:
        active_id = None
    else:
        active_id = active_id.strip()
    payload = {"records": clean_recs, "active_id": active_id}
    global MONGO_CACHE_DATA
    if USE_LOCAL_JSON_DATA:
        _atomic_write_json(DATA_FILE, payload)
        _mongo_save_doc("data_store", payload)
    else:
        MONGO_CACHE_DATA = payload
        _mongo_save_doc("data_store", payload)


def create_channel_id_record(name: str, slot: int = 1) -> Tuple[str, dict]:
    clean_name = name.strip()
    data = read_json_data_for_slot(slot)
    recs: Dict[str, dict] = data.get("records", {})
    new_uid = generate_unique_id_for_channel(slot, set(recs.keys()))
    entry = {"name": clean_name, "message_ids": []}
    recs[new_uid] = entry
    data["records"] = recs
    data["active_id"] = new_uid
    write_json_data_for_slot(data, slot)
    return new_uid, entry


def append_message_id_to_active(message_id: int, slot: int = 1) -> Optional[Tuple[str, str, int]]:
    if not isinstance(message_id, int) or message_id <= 0:
        return None
    data = read_json_data_for_slot(slot)
    active_id = data.get("active_id")
    recs: Dict[str, dict] = data.get("records", {})
    if not active_id or active_id not in recs:
        return None
    entry = _normalize_entry(active_id, recs[active_id])
    existing_list = list(entry["message_ids"])
    if message_id in existing_list:
        return active_id, entry["name"], len(existing_list)

    entry["message_ids"] = existing_list + [message_id]
    recs[active_id] = entry
    data["records"] = recs
    write_json_data_for_slot(data, slot)
    return active_id, entry["name"], len(entry["message_ids"])


def apply_add_msg_ids_input(
    current_ids: List[int], raw_input: str
) -> Tuple[bool, str, List[int]]:
    txt = _normalize_digits(raw_input).strip()
    if not txt:
        return False, "⚠️ Input cannot be empty.", current_ids

    existing = _clean_msg_ids_preserve_order(current_ids)
    body = re.sub(r"^add\s*[-:]\s*", "", txt, flags=re.IGNORECASE).strip()
    if not body:
        return (
            False,
            "⚠️ Provide Message IDs or ranges, e.g.: 10-20, 25, 42, 18",
            existing,
        )

    parsed_msg_ids: Set[int] = set()
    for part in re.split(r"[\s,;]+", body):
        part = part.strip().replace("–", "-").replace("—", "-")
        if not part:
            continue
        if "-" in part:
            bounds = part.split("-", 1)
            if bounds[0].isdigit() and bounds[1].isdigit():
                a, b = int(bounds[0]), int(bounds[1])
                start, end = (a, b) if a <= b else (b, a)
                for mid in range(start, end + 1):
                    if mid > 0:
                        parsed_msg_ids.add(mid)
        elif part.isdigit():
            mid = int(part)
            if mid > 0:
                parsed_msg_ids.add(mid)

    if not parsed_msg_ids:
        return (
            False,
            "⚠️ Send valid Message IDs or ranges, e.g.: 10-20, 25, 42, 18",
            existing,
        )

    sorted_new_ids = sorted(parsed_msg_ids)
    existing_set = set(existing)
    to_append = [mid for mid in sorted_new_ids if mid not in existing_set]
    updated = existing + to_append
    return (
        True,
        f"✅ Added {len(to_append)} Message IDs (sorted low-to-high) below existing list (Total: {len(updated)}).",
        updated,
    )


def apply_set_msg_id_order(
    current_ids: List[int], raw_cmd: str
) -> Tuple[bool, str, List[int]]:
    txt = _normalize_digits(raw_cmd).strip()
    if not txt:
        return False, "⚠️ Input cannot be empty.", current_ids

    ids = _clean_msg_ids_preserve_order(current_ids)
    total = len(ids)
    if total == 0:
        return False, "⚠️ No Message IDs saved under this ID.", ids

    if re.match(r"^all\b", txt, flags=re.IGNORECASE):
        rest = re.sub(r"^all\b[\s:,-]*", "", txt, flags=re.IGNORECASE).strip()
        if not rest:
            return (
                False,
                "⚠️ Provide serial numbers after `all`, e.g.: `all 1,2,75,29,28`",
                ids,
            )

        requested_serials: List[int] = []
        for part in re.split(r"[\s,;]+", rest):
            part = part.strip().replace("–", "-").replace("—", "-")
            if not part:
                continue
            if "-" in part:
                a_s, b_s = part.split("-", 1)
                if a_s.isdigit() and b_s.isdigit():
                    a, b = int(a_s), int(b_s)
                    step = 1 if a <= b else -1
                    for s in range(a, b + step, step):
                        if 1 <= s <= total and s not in requested_serials:
                            requested_serials.append(s)
            elif part.isdigit():
                s = int(part)
                if 1 <= s <= total and s not in requested_serials:
                    requested_serials.append(s)

        if not requested_serials:
            return False, f"⚠️ Enter valid serial numbers between 1 and {total}.", ids

        front_ids = [ids[s - 1] for s in requested_serials]
        front_set = set(front_ids)
        rest_ids = [mid for mid in ids if mid not in front_set]
        new_order = front_ids + rest_ids
        return (
            True,
            f"✅ Reordered serials {requested_serials} to top; remaining {len(rest_ids)} kept below.",
            new_order,
        )

    tokens = [
        t.strip().replace("–", "-").replace("—", "-")
        for t in re.split(r"[\s,;]+", txt)
        if t.strip()
    ]
    if not tokens:
        return False, "⚠️ Invalid order format.", ids

    working = list(ids)
    actions_done: List[str] = []

    for tok in tokens:
        m_move_up = re.match(r"^(\d+)u-(\d+)$", tok, flags=re.IGNORECASE)
        if m_move_up:
            src_s = int(m_move_up.group(1))
            dst_s = int(m_move_up.group(2))
            if not (1 <= src_s <= len(working) and 1 <= dst_s <= len(working)):
                return (
                    False,
                    f"⚠️ Serials out of range (1..{len(working)}) in `{tok}`.",
                    ids,
                )
            src_idx = src_s - 1
            dst_idx = dst_s - 1
            moved_val = working.pop(src_idx)
            if src_idx < dst_idx:
                dst_idx -= 1
            working.insert(dst_idx, moved_val)
            actions_done.append(tok)
            continue

        m_swap = re.match(r"^(\d+)-(\d+)$", tok)
        if m_swap:
            s1 = int(m_swap.group(1))
            s2 = int(m_swap.group(2))
            if not (1 <= s1 <= len(working) and 1 <= s2 <= len(working)):
                return (
                    False,
                    f"⚠️ Serials out of range (1..{len(working)}) in `{tok}`.",
                    ids,
                )
            idx1, idx2 = s1 - 1, s2 - 1
            working[idx1], working[idx2] = working[idx2], working[idx1]
            actions_done.append(tok)
            continue

        return (
            False,
            "⚠️ Use `all 1,2,75,29,28`, `1-3` (swap), or `20u-13` (move up).",
            ids,
        )

    return True, f"✅ Updated order ({', '.join(actions_done)}).", working


# ============================================================
# In-Memory User-Locked Single Active Time Link Store (No JSON)
# ============================================================
@dataclass
class TempLinkEntry:
    temp_id: str
    owner_user_id: int
    real_unique_id: str
    expires_at: float
    prompt_chat_id: int
    prompt_message_id: int
    allowed_user_ids: Set[int]
    user_id_overrides: Dict[int, str]
    custom_msg_ids: Optional[List[int]] = None
    custom_label: Optional[str] = None
    cleanup_task: Optional[asyncio.Task] = None


TEMP_ID_MAP: Dict[str, TempLinkEntry] = {}
USER_ACTIVE_TEMP_ID: Dict[int, str] = {}


def _remove_temp_entry(temp_id: str, delete_prompt: bool = False) -> None:
    entry = TEMP_ID_MAP.pop(temp_id, None)
    if not entry:
        return
    if USER_ACTIVE_TEMP_ID.get(entry.owner_user_id) == temp_id:
        USER_ACTIVE_TEMP_ID.pop(entry.owner_user_id, None)
    if entry.cleanup_task and not entry.cleanup_task.done():
        entry.cleanup_task.cancel()
    if delete_prompt and entry.prompt_chat_id and entry.prompt_message_id:
        asyncio.create_task(
            _delete_after_delay(
                app, entry.prompt_chat_id, entry.prompt_message_id, delay=0.0
            )
        )


def _prune_expired_temp_ids() -> None:
    now = time.monotonic()
    expired = [k for k, v in TEMP_ID_MAP.items() if v.expires_at <= now]
    for k in expired:
        _remove_temp_entry(k, delete_prompt=True)


def revoke_user_previous_temp_link(user_id: int) -> None:
    _prune_expired_temp_ids()
    prev_temp_id = USER_ACTIVE_TEMP_ID.pop(user_id, None)
    if prev_temp_id:
        _remove_temp_entry(prev_temp_id, delete_prompt=True)


def create_user_temp_link(
    owner_user_id: int,
    real_unique_id: str,
    multi_user_ids: Optional[Dict[int, str]] = None,
    custom_msg_ids: Optional[List[int]] = None,
    custom_label: Optional[str] = None,
) -> TempLinkEntry:
    revoke_user_previous_temp_link(owner_user_id)
    now = time.monotonic()

    while True:
        digit_len = random.randint(1, 20)
        if digit_len == 1:
            temp_id = str(random.randint(1, 9))
        else:
            first_digit = str(random.randint(1, 9))
            rest_digits = "".join(
                random.choice(string.digits) for _ in range(digit_len - 1)
            )
            temp_id = first_digit + rest_digits
        if temp_id not in TEMP_ID_MAP:
            break

    allowed_set: Set[int] = {owner_user_id}
    overrides: Dict[int, str] = {owner_user_id: real_unique_id}
    if multi_user_ids:
        for uid, mapped_real_id in multi_user_ids.items():
            if isinstance(uid, int) and mapped_real_id:
                allowed_set.add(uid)
                overrides[uid] = mapped_real_id

    entry = TempLinkEntry(
        temp_id=temp_id,
        owner_user_id=owner_user_id,
        real_unique_id=real_unique_id,
        expires_at=now + TEMP_ID_TTL_SECONDS,
        prompt_chat_id=0,
        prompt_message_id=0,
        allowed_user_ids=allowed_set,
        user_id_overrides=overrides,
        custom_msg_ids=custom_msg_ids,
        custom_label=custom_label,
        cleanup_task=None,
    )
    TEMP_ID_MAP[temp_id] = entry
    USER_ACTIVE_TEMP_ID[owner_user_id] = temp_id
    return entry


def resolve_temp_link_for_user(
    temp_id: str, requester_user_id: int
) -> Tuple[Optional[TempLinkEntry], str]:
    _prune_expired_temp_ids()
    entry = TEMP_ID_MAP.get(temp_id)
    if not entry:
        return None, "expired"
    if entry.expires_at <= time.monotonic():
        _remove_temp_entry(temp_id, delete_prompt=True)
        return None, "expired"
    if requester_user_id not in entry.allowed_user_ids:
        return None, "forbidden"
    return entry, "ok"


async def _expire_temp_link_after_delay(
    temp_id: str, delay: float = TEMP_ID_TTL_SECONDS
) -> None:
    try:
        await asyncio.sleep(delay)
        _remove_temp_entry(temp_id, delete_prompt=True)
    except asyncio.CancelledError:
        pass


# ============================================================
# Filter Data (filter_data.json), Strict Validation & Filter UIDs
# ============================================================
_MULTI_CODE_BRACKET_RE = re.compile(r"\[([^\[\]]+)\]")


def _extract_codes_from_title(title: str) -> Set[str]:
    codes: Set[str] = set()
    for match in _MULTI_CODE_BRACKET_RE.finditer(title or ""):
        inner = match.group(1)
        parts = [p.strip().lower() for p in inner.split(",")]
        if len(parts) > 1 or all(p in ("l", "s", "i") for p in parts if p):
            for p in parts:
                if p in ("l", "s", "i"):
                    codes.add(p)
    return codes


def has_code_l(title: str) -> bool:
    return "l" in _extract_codes_from_title(title)


def has_code_s(title: str) -> bool:
    return "s" in _extract_codes_from_title(title)


def has_code_i(title: str) -> bool:
    return "i" in _extract_codes_from_title(title)


def display_clean_title(title: str) -> str:
    def _clean_match(m: re.Match) -> str:
        inner = m.group(1)
        parts = [p.strip().lower() for p in inner.split(",")]
        if parts and all(p in ("l", "s", "i") for p in parts):
            return ""
        return m.group(0)

    cleaned = _MULTI_CODE_BRACKET_RE.sub(_clean_match, title or "")
    cleaned = re.sub(r"\s{2,}", " ", cleaned).strip()
    return cleaned or (title or "").strip()


def is_hidden_from_search(node: dict) -> bool:
    title = str(node.get("title") or "")
    if has_code_l(title) or has_code_s(title):
        return True
    linked_val = node.get("id")
    if isinstance(linked_val, str) and linked_val.strip():
        return True
    return False


def should_node_have_filter_uid(node: dict) -> bool:
    title = str(node.get("title") or "")
    if has_code_i(title):
        return True
    if not is_hidden_from_search(node):
        return True
    return False


def _collect_all_filter_uids(buttons: List[dict]) -> Set[str]:
    uids: Set[str] = set()

    def _walk(cur_list: List[dict]) -> None:
        for n in cur_list:
            if not isinstance(n, dict):
                continue
            u = n.get("uid")
            if isinstance(u, str) and u.strip():
                uids.add(u.strip())
            subs = n.get("subs")
            if isinstance(subs, list) and subs:
                _walk(subs)

    _walk(buttons)
    return uids


def _ensure_filter_uids(buttons: List[dict]) -> bool:
    changed = False
    used_uids = _collect_all_filter_uids(buttons)

    def _walk(cur_list: List[dict]) -> None:
        nonlocal changed
        for n in cur_list:
            if not isinstance(n, dict):
                continue
            cur_u = n.get("uid")
            if isinstance(cur_u, str) and cur_u.strip():
                clean_u = cur_u.strip()
                if clean_u.isdigit() or len(clean_u) < MIN_ID_LEN:
                    new_u = generate_shortest_unique_id(used_uids, require_digit=True)
                    used_uids.discard(clean_u)
                    used_uids.add(new_u)
                    n["uid"] = new_u
                    changed = True
            elif should_node_have_filter_uid(n):
                new_u = generate_shortest_unique_id(used_uids, require_digit=True)
                used_uids.add(new_u)
                n["uid"] = new_u
                changed = True

            subs = n.get("subs")
            if isinstance(subs, list) and subs:
                _walk(subs)

    _walk(buttons)
    return changed


def find_node_path_by_filter_uid(
    buttons: List[dict], target_uid: str
) -> Optional[List[int]]:
    t = target_uid.strip()
    if not t:
        return None

    def _walk(cur_list: List[dict], cur_path: List[int]) -> Optional[List[int]]:
        for idx, n in enumerate(cur_list):
            if not isinstance(n, dict):
                continue
            p = cur_path + [idx]
            u = str(n.get("uid") or "").strip()
            if u == t:
                return p
            subs = n.get("subs")
            if isinstance(subs, list) and subs:
                found = _walk(subs, p)
                if found is not None:
                    return found
        return None

    return _walk(buttons, [])


def build_node_reconstruct_code(node: dict) -> str:
    title = str(node.get("title") or "").strip()
    subs = node.get("subs") if isinstance(node.get("subs"), list) else []
    if subs:
        sub_codes = [build_node_reconstruct_code(s) for s in subs if isinstance(s, dict)]
        joined_subs = " / ".join(sc for sc in sub_codes if sc)
        return f"{title} > {joined_subs}" if joined_subs else title

    linked_id = str(node.get("id") or "").strip()
    if linked_id:
        suffix = "=" if node.get("direct") else ""
        return f"{title} = [{linked_id}]{suffix}"
    return title


def _strip_brackets(val: str) -> str:
    v = val.strip()
    if len(v) >= 2 and v.startswith("[") and v.endswith("]"):
        v = v[1:-1].strip()
    return v


def _parse_id_spec(raw_id_str: str) -> Tuple[Optional[str], bool]:
    s = raw_id_str.strip()
    if not s:
        return None, False
    direct_send = False
    if s.endswith("="):
        direct_send = True
        s = s[:-1].strip()
    s = _strip_brackets(s)
    if not s:
        return None, False
    if "[" in s or "]" in s or "=" in s or ">" in s:
        return None, False
    return s, direct_send


def _validate_bracket_codes_in_title(title: str) -> Tuple[bool, str]:
    """
    Validates bracket groups in title.
    Rejects malformed brackets like [], [a,,b], [x], or unclosed/unmatched brackets.
    """
    if title.count("[") != title.count("]"):
        return False, "Unmatched '[' or ']' bracket in filter format."
    for m in _MULTI_CODE_BRACKET_RE.finditer(title):
        inner = m.group(1).strip()
        if not inner:
            return False, "Empty '[]' bracket is not allowed in filter format."
        raw_parts = [p.strip().lower() for p in m.group(1).split(",")]
        if any(p == "" for p in raw_parts):
            return False, "Invalid comma in bracket code (e.g. [a,,b])."
        if all(p in ("l", "s", "i") for p in raw_parts):
            continue
        return False, f"Invalid code '[{m.group(1)}]'. Allowed codes: [l], [s], [i]."
    return True, ""


def _parse_title_and_id_spec(
    segment: str,
) -> Tuple[bool, str, str, Optional[str], bool]:
    """
    Returns: (is_valid, error_msg, title, linked_id, direct_send)
    """
    seg = segment.strip()
    if not seg:
        return False, "Empty button segment.", "", None, False

    if "=" in seg:
        if seg.count("=") > 1:
            return False, "Too many '=' signs in segment.", "", None, False
        left, right = seg.split("=", 1)
        t = left.strip()
        r_raw = right.strip()
        if not t:
            return False, "Button title cannot be empty before '='.", "", None, False
        if not r_raw or r_raw == "=":
            return False, "ID or Link cannot be empty after '='.", "", None, False
        ok_b, err_b = _validate_bracket_codes_in_title(t)
        if not ok_b:
            return False, err_b, "", None, False
        rid, is_direct = _parse_id_spec(r_raw)
        if not rid:
            return False, f"Invalid ID/Link format after '=': '{r_raw}'.", "", None, False
        return True, "", t, rid, is_direct

    ok_b, err_b = _validate_bracket_codes_in_title(seg)
    if not ok_b:
        return False, err_b, "", None, False
    return True, "", seg, None, False


def _validate_filter_line_syntax(line: str) -> Tuple[bool, str]:
    """
    Validates filter creation syntax before touching filter_data.json.
    """
    if not line or not line.strip():
        return False, "Empty text is not allowed."
    if "\n" in line or "\r" in line:
        return False, "Multi-line input is not allowed in filter format."

    if ">" in line:
        raw_chain = line.split(">")
        if any(not part.strip() for part in raw_chain):
            return False, "Invalid '>' chain: missing button name before or after '>'."
        chain_parts = [part.strip() for part in raw_chain]
        if len(chain_parts) < 2:
            return False, "Use valid '>' format, e.g.: button 01 > sub 1 = id"

        for idx, part in enumerate(chain_parts):
            if idx < len(chain_parts) - 1:
                if "/" in part:
                    return (
                        False,
                        "Use '/' only on the last sub-button group, not intermediate parent nodes.",
                    )
                ok_p, err_p, _, lid, _ = _parse_title_and_id_spec(part)
                if not ok_p:
                    return False, err_p
                if lid:
                    return (
                        False,
                        "Parent node that has '>' sub-buttons cannot have a direct '=' ID.",
                    )
            else:
                raw_leaves = part.split("/")
                if any(not lf.strip() for lf in raw_leaves):
                    return False, "Empty sub-button name around '/'."
                for lf in raw_leaves:
                    ok_l, err_l, _, _, _ = _parse_title_and_id_spec(lf)
                    if not ok_l:
                        return False, err_l
        return True, ""

    if "/" in line:
        raw_parts = line.split("/")
        if any(not p.strip() for p in raw_parts):
            return False, "Empty button name around '/'."
        for p in raw_parts:
            ok_p, err_p, _, _, _ = _parse_title_and_id_spec(p)
            if not ok_p:
                return False, err_p
        return True, ""

    ok_s, err_s, _, _, _ = _parse_title_and_id_spec(line)
    if not ok_s:
        return False, err_s
    return True, ""


def _clean_filter_node(node: object) -> Optional[dict]:
    if not isinstance(node, dict):
        return None
    raw_title = node.get("title")
    if not isinstance(raw_title, str) or not raw_title.strip():
        return None
    title = raw_title.strip()

    clean_subs: List[dict] = []
    raw_subs = node.get("subs")
    if isinstance(raw_subs, list):
        for s in raw_subs:
            cleaned_sub = _clean_filter_node(s)
            if cleaned_sub:
                clean_subs.append(cleaned_sub)

    out: dict = {"title": title}
    raw_uid = node.get("uid")
    if isinstance(raw_uid, str) and raw_uid.strip():
        out["uid"] = raw_uid.strip()

    if clean_subs:
        out["subs"] = clean_subs
    else:
        raw_id = node.get("id")
        if isinstance(raw_id, str):
            clean_id = raw_id.strip()
            if clean_id:
                out["id"] = clean_id
                if node.get("direct"):
                    out["direct"] = True
    return out


def ensure_filter_file() -> None:
    if not FILTER_FILE.exists():
        _atomic_write_json(FILTER_FILE, {"b": []})


def read_filter_data() -> dict:
    global MONGO_CACHE_FILTER
    if not USE_LOCAL_JSON_DATA:
        if MONGO_CACHE_FILTER is None:
            MONGO_CACHE_FILTER = _mongo_load_doc("filter_data") or {"b": []}
        return json.loads(json.dumps(MONGO_CACHE_FILTER))
    ensure_filter_file()
    try:
        raw = FILTER_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {"b": []}
        parsed = json.loads(raw)
        if isinstance(parsed, list):
            raw_list = parsed
        elif isinstance(parsed, dict):
            raw_list = parsed.get("b")
            if not isinstance(raw_list, list):
                raw_list = (
                    parsed.get("buttons")
                    if isinstance(parsed.get("buttons"), list)
                    else []
                )
        else:
            raw_list = []

        cleaned_list: List[dict] = []
        for item in raw_list:
            c_node = _clean_filter_node(item)
            if c_node:
                cleaned_list.append(c_node)

        if _ensure_filter_uids(cleaned_list):
            _atomic_write_json(FILTER_FILE, {"b": cleaned_list})

        return {"b": cleaned_list}
    except Exception as e:
        logger.error("Error reading filter_data.json (file not reset): %s", e)
        _backup_corrupt_file(FILTER_FILE)
        return {"b": []}


def write_filter_data(data: dict) -> None:
    if not isinstance(data, dict):
        return
    raw_list = data.get("b")
    if not isinstance(raw_list, list):
        raw_list = []
    cleaned_list: List[dict] = []
    for item in raw_list:
        c_node = _clean_filter_node(item)
        if c_node:
            cleaned_list.append(c_node)
    _ensure_filter_uids(cleaned_list)
    payload_f = {"b": cleaned_list}
    global MONGO_CACHE_FILTER
    if USE_LOCAL_JSON_DATA:
        _atomic_write_json(FILTER_FILE, payload_f)
        _mongo_save_doc("filter_data", payload_f)
    else:
        MONGO_CACHE_FILTER = payload_f
        _mongo_save_doc("filter_data", payload_f)


def get_node_by_path(buttons: List[dict], path: List[int]) -> Optional[dict]:
    cur_list = buttons
    node: Optional[dict] = None
    for idx in path:
        if not isinstance(cur_list, list) or idx < 0 or idx >= len(cur_list):
            return None
        node = cur_list[idx]
        cur_list = node.get("subs", []) if isinstance(node.get("subs"), list) else []
    return node


def delete_node_by_path(buttons: List[dict], path: List[int]) -> bool:
    if not path:
        return False
    cur_list = buttons
    for idx in path[:-1]:
        if idx < 0 or idx >= len(cur_list):
            return False
        subs = cur_list[idx].get("subs")
        if not isinstance(subs, list):
            return False
        cur_list = subs
    target_idx = path[-1]
    if 0 <= target_idx < len(cur_list):
        cur_list.pop(target_idx)
        return True
    return False


def _append_node_allow_duplicate_name(
    target_list: List[dict],
    title: str,
    linked_id: Optional[str],
    direct_send: bool,
    used_uids: Set[str],
) -> Tuple[int, dict]:
    new_node: dict = {"title": title}
    if linked_id:
        new_node["id"] = linked_id
        if direct_send:
            new_node["direct"] = True
    if should_node_have_filter_uid(new_node):
        uid = generate_shortest_unique_id(used_uids, require_digit=True)
        used_uids.add(uid)
        new_node["uid"] = uid
    target_list.append(new_node)
    return len(target_list) - 1, new_node


def _apply_chain_into_list(
    base_list: List[dict], chain_parts: List[str], used_uids: Set[str]
) -> List[dict]:
    intermediate_parts = chain_parts[:-1]
    last_part = chain_parts[-1]

    cur_list = base_list
    for mid in intermediate_parts:
        _, _, mid_title, _, _ = _parse_title_and_id_spec(mid)
        if not mid_title:
            continue
        _, m_node = _append_node_allow_duplicate_name(
            cur_list, mid_title, None, False, used_uids
        )
        m_node.pop("id", None)
        m_node.pop("direct", None)
        cur_list = m_node.setdefault("subs", [])

    leaf_items = [x.strip() for x in last_part.split("/") if x.strip()]
    added_nodes: List[dict] = []
    for leaf in leaf_items:
        _, _, l_title, l_id, l_direct = _parse_title_and_id_spec(leaf)
        if not l_title:
            continue
        _, l_node = _append_node_allow_duplicate_name(
            cur_list, l_title, l_id, l_direct, used_uids
        )
        added_nodes.append(l_node)
    return added_nodes


def _format_created_links_html(
    nodes: List[dict], bot1_username: Optional[str]
) -> str:
    if not bot1_username:
        return ""
    lines: List[str] = []
    for n in nodes:
        u = n.get("uid")
        if isinstance(u, str) and u.strip():
            link = f"https://t.me/{bot1_username}?start={u.strip()}"
            lines.append(
                f"<b>• {html.escape(display_clean_title(n['title']))}:</b> <code>{html.escape(link)}</code>"
            )
    if not lines:
        return ""
    return "\n\n<b>🔗 Button Links:</b>\n" + "\n".join(lines)


def process_filter_input_line(
    raw_line: str, bot1_username: Optional[str] = None
) -> str:
    line = raw_line.strip()
    is_ok, err_reason = _validate_filter_line_syntax(line)
    if not is_ok:
        return (
            f"<b>⚠️ Invalid filter format! Not saved.</b>\n"
            f"<b>Reason: {html.escape(err_reason)}</b>"
        )

    data = read_filter_data()
    root_list = data.get("b", [])
    used_uids = _collect_all_filter_uids(root_list)

    if ">" in line:
        chain_parts = [p.strip() for p in line.split(">") if p.strip()]
        _, _, parent_title, _, _ = _parse_title_and_id_spec(chain_parts[0])
        _, parent_node = _append_node_allow_duplicate_name(
            root_list, parent_title, None, False, used_uids
        )
        parent_node.pop("id", None)
        parent_node.pop("direct", None)
        subs_list: List[dict] = parent_node.setdefault("subs", [])

        added_nodes = _apply_chain_into_list(subs_list, chain_parts[1:], used_uids)
        write_filter_data({"b": root_list})
        all_touch = ([parent_node] if parent_node.get("uid") else []) + added_nodes
        links_html = _format_created_links_html(all_touch, bot1_username)
        names_html = ", ".join(
            f"<b>{html.escape(x['title'])}</b>" for x in added_nodes
        )
        return (
            f"<b>✅ Saved sub-buttons under {html.escape(parent_title)}:</b> {names_html}"
            f"{links_html}"
        )

    if "=" in line:
        _, _, btn_title, linked_id, direct_send = _parse_title_and_id_spec(line)
        _, new_node = _append_node_allow_duplicate_name(
            root_list, btn_title, linked_id, direct_send, used_uids
        )
        write_filter_data({"b": root_list})
        links_html = _format_created_links_html([new_node], bot1_username)
        return f"<b>✅ Button {html.escape(btn_title)} saved.</b>{links_html}"

    if "/" in line:
        parts = [p.strip() for p in line.split("/") if p.strip()]
        added_nodes = []
        for p in parts:
            _, _, p_title, p_id, p_direct = _parse_title_and_id_spec(p)
            _, n_obj = _append_node_allow_duplicate_name(
                root_list, p_title, p_id, p_direct, used_uids
            )
            added_nodes.append(n_obj)
        write_filter_data({"b": root_list})
        names_html = ", ".join(
            f"<b>{html.escape(x['title'])}</b>" for x in added_nodes
        )
        links_html = _format_created_links_html(added_nodes, bot1_username)
        return f"<b>✅ Buttons added:</b> {names_html}{links_html}"

    _, _, single_title, _, _ = _parse_title_and_id_spec(line)
    _, single_node = _append_node_allow_duplicate_name(
        root_list, single_title, None, False, used_uids
    )
    write_filter_data({"b": root_list})
    links_html = _format_created_links_html([single_node], bot1_username)
    return f"<b>✅ Button {html.escape(single_title)} added.</b>{links_html}"


def add_sub_buttons_to_node(
    buttons: List[dict],
    path: List[int],
    raw_text: str,
    bot1_username: Optional[str] = None,
) -> Tuple[bool, str]:
    node = get_node_by_path(buttons, path)
    if node is None:
        return False, "<b>❌ Button not found.</b>"

    txt = raw_text.strip()
    is_ok, err_reason = _validate_filter_line_syntax(txt)
    if not is_ok:
        return False, (
            f"<b>⚠️ Invalid sub-button format! Not saved.</b>\n"
            f"<b>Reason: {html.escape(err_reason)}</b>"
        )

    node.pop("id", None)
    node.pop("direct", None)
    subs_list: List[dict] = node.setdefault("subs", [])
    used_uids = _collect_all_filter_uids(buttons)

    if ">" in txt:
        chain_parts = [p.strip() for p in txt.split(">") if p.strip()]
        added_nodes = _apply_chain_into_list(subs_list, chain_parts, used_uids)
    else:
        items = [x.strip() for x in txt.split("/") if x.strip()]
        added_nodes = []
        for item in items:
            _, _, t, lid, ldir = _parse_title_and_id_spec(item)
            _, n_obj = _append_node_allow_duplicate_name(
                subs_list, t, lid, ldir, used_uids
            )
            added_nodes.append(n_obj)

    if not added_nodes:
        return False, "<b>⚠️ No valid sub-buttons found.</b>"

    names_html = ", ".join(f"<b>{html.escape(x['title'])}</b>" for x in added_nodes)
    links_html = _format_created_links_html(added_nodes, bot1_username)
    return True, (
        f"<b>✅ Saved sub-buttons under {html.escape(node['title'])}:</b> {names_html}"
        f"{links_html}"
    )


def get_button_category_key(title: str) -> str:
    cleaned = _normalize_digits(display_clean_title(title).strip())
    if not cleaned:
        return "special"
    first_char = cleaned[0]
    if "a" <= first_char.lower() <= "z":
        return f"letter_{first_char.upper()}"
    if "0" <= first_char <= "9":
        return "number"
    return "special"


def get_category_display_name(cat_key: str) -> str:
    if cat_key == "special":
        return "Special character"
    if cat_key == "number":
        return "Number"
    if cat_key.startswith("letter_") and len(cat_key) == 8:
        return f"Letter {cat_key[-1]}"
    return cat_key


def get_categorized_nodes(
    node_entries: List[Tuple[List[int], dict]],
) -> Dict[str, List[Tuple[List[int], dict]]]:
    buckets: Dict[str, List[Tuple[List[int], dict]]] = {}
    for item_path, btn in node_entries:
        cat_key = get_button_category_key(btn["title"])
        buckets.setdefault(cat_key, []).append((item_path, btn))
    return buckets


def get_ordered_active_categories(
    buckets: Dict[str, List[Tuple[List[int], dict]]],
) -> List[str]:
    ordered: List[str] = []
    for ch in string.ascii_uppercase:
        lk = f"letter_{ch}"
        if buckets.get(lk):
            ordered.append(lk)
    if buckets.get("number"):
        ordered.append("number")
    if buckets.get("special"):
        ordered.append("special")
    return ordered


def _extract_alnum_lower(s: str) -> str:
    norm = _normalize_digits(s).lower()
    return "".join(ch for ch in norm if ch.isalnum())


def _match_score(title: str, query: str) -> Optional[int]:
    clean_t = display_clean_title(title)
    q_alnum = _extract_alnum_lower(query)
    t_alnum = _extract_alnum_lower(clean_t)
    q_has_special = any(not ch.isalnum() for ch in _normalize_digits(query).strip())
    t_has_special = any(not ch.isalnum() for ch in _normalize_digits(clean_t).strip())

    if q_alnum:
        if q_alnum not in t_alnum:
            return None
        score = len(q_alnum) * 10
        if t_alnum == q_alnum:
            score += 500
        elif t_alnum.startswith(q_alnum):
            score += 250
        else:
            pos = t_alnum.find(q_alnum)
            score += max(0, 100 - pos * 5)
        if clean_t.strip().lower() == query.strip().lower():
            score += 100
        return score

    if q_has_special and (t_has_special or t_alnum):
        return 10 if t_has_special else 1
    return None


def search_all_buttons(
    buttons: List[dict], query: str
) -> List[Tuple[List[int], dict]]:
    scored: List[Tuple[int, List[int], dict]] = []

    def _walk(cur_list: List[dict], cur_path: List[int]) -> None:
        for idx, node in enumerate(cur_list):
            if not isinstance(node, dict):
                continue
            p = cur_path + [idx]
            if not is_hidden_from_search(node):
                sc = _match_score(node.get("title", ""), query)
                if sc is not None:
                    scored.append((sc, p, node))
            subs = node.get("subs")
            if isinstance(subs, list) and subs:
                _walk(subs, p)

    _walk(buttons, [])
    scored.sort(key=lambda item: (-item[0], item[1]))
    return [(p, node) for _, p, node in scored]


# ============================================================
# Channel Caption Parser (Quality & Episode List in Serial Order)
# ============================================================
_QUALITY_PATTERN = re.compile(r"Quality\s*:\s*([^\r\n]+)", re.IGNORECASE)
_EPISODE_LINE_PATTERN = re.compile(r"(Episode\s*-\s*[^\r\n]+)", re.IGNORECASE)


def _extract_message_text(msg: Optional[Message]) -> str:
    if not msg:
        return ""
    return (msg.caption or msg.text or "").strip()


def _extract_quality_label(caption: str) -> Optional[str]:
    if not caption:
        return None
    m = _QUALITY_PATTERN.search(caption)
    if not m:
        return None
    val = m.group(1).strip()
    return val if val else None


def _extract_episode_label(caption: str) -> Optional[str]:
    if not caption:
        return None
    for raw_line in caption.splitlines():
        line = raw_line.strip()
        if not line:
            continue
        m = _EPISODE_LINE_PATTERN.search(line)
        if m:
            ep_str = m.group(1).strip()
            if ep_str:
                return ep_str
    return None


async def analyze_channel_messages_for_id(
    fetch_client: Client, unique_id: str
) -> dict:
    result = {
        "name": unique_id,
        "ordered_msg_ids": [],
        "qualities": {},
        "episodes": {},
    }
    slot, rec, _ = find_record_across_stores(unique_id)
    target_ch_id = get_channel_id_for_slot(slot or 1)
    if target_ch_id is None or not isinstance(rec, dict):
        return result

    name = str(rec.get("name") or unique_id)
    ordered_ids = _clean_msg_ids_preserve_order(rec.get("message_ids") or [])
    result["name"] = name
    result["ordered_msg_ids"] = ordered_ids

    if not ordered_ids:
        return result

    qualities: Dict[str, List[int]] = {}
    episodes: Dict[str, List[int]] = {}

    msg_map: Dict[int, Message] = {}
    for i in range(0, len(ordered_ids), 100):
        chunk = ordered_ids[i : i + 100]
        try:
            fetched = await fetch_client.get_messages(target_ch_id, chunk)
            if isinstance(fetched, list):
                for m in fetched:
                    if m and getattr(m, "id", None):
                        msg_map[m.id] = m
            elif fetched and getattr(fetched, "id", None):
                msg_map[fetched.id] = fetched
        except Exception as e:
            logger.warning("get_messages chunk error: %s", e)

    missing_in_analysis: Set[int] = set()
    for mid in ordered_ids:
        m = msg_map.get(mid)
        if not m or getattr(m, "empty", False):
            missing_in_analysis.add(mid)
            continue
        cap = _extract_message_text(m)
        if not cap:
            continue

        q_label = _extract_quality_label(cap)
        if q_label:
            q_list = qualities.setdefault(q_label, [])
            if mid not in q_list:
                q_list.append(mid)

        ep_label = _extract_episode_label(cap)
        if ep_label:
            ep_list = episodes.setdefault(ep_label, [])
            if mid not in ep_list:
                ep_list.append(mid)

    # Auto-deletion of missing/invalid message IDs disabled so disconnected channels never wipe saved IDs
    result["qualities"] = qualities
    result["episodes"] = episodes
    return result


BOT1_ID_MENU_SESSIONS: Dict[Tuple[int, str], dict] = {}
SEARCH_MSG_QUERIES: Dict[Tuple[int, int], str] = {}
SEARCH_MSG_ROOT: Dict[Tuple[int, int], Tuple[List[int], int]] = {}


def _save_search_msg_ctx(msg: Optional[Message], query: str) -> None:
    if msg and getattr(msg, "chat", None) and getattr(msg, "id", None) and query:
        SEARCH_MSG_QUERIES[(msg.chat.id, msg.id)] = query


def _get_search_msg_query(msg: Optional[Message], fallback: str = "") -> str:
    if msg and getattr(msg, "chat", None) and getattr(msg, "id", None):
        saved = SEARCH_MSG_QUERIES.get((msg.chat.id, msg.id))
        if saved:
            return saved
    return fallback


def _new_menu_session_key() -> str:
    return "".join(random.choice(string.ascii_letters + string.digits) for _ in range(8))


# ============================================================
# Dynamic Jump Step Helpers (10+ -> 1,5 | 20+ -> 1,5,10 | 30+ -> 1,5,10,15)
# ============================================================
def get_available_jump_steps(total_pages: int) -> List[int]:
    if total_pages > 30:
        return [1, 5, 10, 15]
    if total_pages > 20:
        return [1, 5, 10]
    if total_pages > 10:
        return [1, 5]
    return []


def normalize_jump_for_pages(current_jump: int, total_pages: int) -> int:
    steps = get_available_jump_steps(total_pages)
    if not steps:
        return 1
    return current_jump if current_jump in steps else 1


def compute_next_page_with_jump(
    current_page: int, max_page: int, jump: int, direction: int
) -> int:
    if max_page <= 0:
        return 0
    step = max(1, int(jump))
    if step == 1:
        return max(0, min(max_page, current_page + direction))

    cur_num = current_page + 1
    if direction > 0:
        rem = cur_num % step
        target_num = cur_num + (step - rem if rem != 0 else step)
    else:
        rem = cur_num % step
        target_num = cur_num - (rem if rem != 0 else step)

    target_page = target_num - 1
    return max(0, min(max_page, target_page))


def build_pagination_rows(
    page: int,
    max_page: int,
    jump: int,
    prev_cb: str,
    next_cb: str,
    jump_cb_builder,
) -> List[List[InlineKeyboardButton]]:
    rows: List[List[InlineKeyboardButton]] = []
    total_pages = max_page + 1
    steps = get_available_jump_steps(total_pages)
    active_jump = normalize_jump_for_pages(jump, total_pages)

    if total_pages > 1:
        nav_row: List[InlineKeyboardButton] = []
        if page > 0:
            nav_row.append(InlineKeyboardButton("⬅️ Prev", callback_data=prev_cb))
        nav_row.append(
            InlineKeyboardButton(f"{page + 1}/{total_pages}", callback_data="noop")
        )
        if page < max_page:
            nav_row.append(InlineKeyboardButton("Next ➡️", callback_data=next_cb))
        rows.append(nav_row)

    if steps:
        j_row = [
            InlineKeyboardButton(
                f"[{s}]" if s == active_jump else f"{s}",
                callback_data=jump_cb_builder(s),
            )
            for s in steps
        ]
        rows.append(j_row)

    return rows


def paginate_items_with_jump(
    items: list,
    page: int,
    jump: int,
    per_page: int,
    prev_cb_builder,
    next_cb_builder,
    jump_cb_builder,
) -> Tuple[list, int, int, int, int, int, List[List[InlineKeyboardButton]]]:
    """
    Unified pagination helper (10 items/page by default) with dynamic jump steps
    (10+ -> 1,5 | 20+ -> 1,5,10 | 30+ -> 1,5,10,15).
    Returns: (slice_items, start_idx, page, max_page, total_pages, active_jump, nav_rows)
    """
    total = len(items)
    eff_per_page = max(1, int(per_page))
    max_page = max(0, (total - 1) // eff_per_page) if total else 0
    total_pages = max_page + 1
    cur_page = max(0, min(int(page), max_page))
    active_jump = normalize_jump_for_pages(jump, total_pages)

    start_idx = cur_page * eff_per_page
    end_idx = min(start_idx + eff_per_page, total)
    slice_items = items[start_idx:end_idx]

    next_page = compute_next_page_with_jump(cur_page, max_page, active_jump, +1)
    prev_page = compute_next_page_with_jump(cur_page, max_page, active_jump, -1)

    nav_rows = build_pagination_rows(
        page=cur_page,
        max_page=max_page,
        jump=active_jump,
        prev_cb=prev_cb_builder(prev_page, active_jump),
        next_cb=next_cb_builder(next_page, active_jump),
        jump_cb_builder=lambda s: jump_cb_builder(cur_page, s),
    )
    return slice_items, start_idx, cur_page, max_page, total_pages, active_jump, nav_rows


def format_numbered_items_message(
    header_title: str,
    subtitle: str,
    numbered_lines: List[str],
    footer: str = "",
) -> str:
    parts: List[str] = []
    if header_title:
        parts.append(f"<b>{html.escape(header_title)}</b>")
    if subtitle:
        parts.append(f"<b>{html.escape(subtitle)}</b>")
    if numbered_lines:
        bold_items = [f"<b>{html.escape(line)}</b>" for line in numbered_lines]
        parts.append(f"\n<b>{SEP_LINE}</b>\n".join(bold_items))
    if footer:
        parts.append(f"<b>{html.escape(footer)}</b>")
    return "\n\n".join(p for p in parts if p is not None and p != "")


# ============================================================
# Helpers & State
# ============================================================
def clean_text_input(raw: str) -> str:
    return (
        raw.replace("\u00a0", " ")
        .replace("\u200b", "")
        .replace("\ufeff", "")
        .strip()
    )


def parse_serial_ranges(raw: str, max_serial: int) -> Optional[List[int]]:
    raw = _normalize_digits(raw).replace(" ", "").replace("–", "-").replace("—", "-")
    if not raw:
        return None
    result: Set[int] = set()
    for part in raw.split(","):
        if not part:
            continue
        if "-" in part:
            try:
                a, b = part.split("-", 1)
                start, end = int(a), int(b)
            except Exception:
                return None
            if start > end:
                start, end = end, start
            if start < 1 or end > max_serial:
                return None
            for i in range(start, end + 1):
                result.add(i)
        else:
            if not part.isdigit():
                return None
            val = int(part)
            if val < 1 or val > max_serial:
                return None
            result.add(val)
    return sorted(result)


async def safe_answer(
    cb: CallbackQuery, text: Optional[str] = None, alert: bool = False
) -> None:
    try:
        await cb.answer(text or "", show_alert=alert)
    except Exception:
        pass


async def safe_edit_message(
    message: Optional[Message],
    text: str,
    reply_markup: Optional[InlineKeyboardMarkup] = None,
) -> None:
    if not message:
        return
    try:
        await message.edit_text(text, reply_markup=reply_markup)
    except Exception:
        try:
            await message.reply_text(text, reply_markup=reply_markup)
        except Exception:
            pass


async def _delete_after_delay(
    client: Client, chat_id: int, message_id: int, delay: float = 1.0
) -> None:
    if delay > 0:
        await asyncio.sleep(delay)
    try:
        await client.delete_messages(chat_id, message_id)
    except Exception as e:
        logger.debug("Message delete skipped (%s): %s", message_id, e)


async def _cleanup_previous_pin_service_messages(
    client: Client, chat_id: int, current_msg_id: int
) -> None:
    for mid in sorted(RECENT_PIN_SERVICE_IDS):
        if mid != current_msg_id:
            try:
                await client.delete_messages(chat_id, mid)
            except Exception:
                pass
            RECENT_PIN_SERVICE_IDS.discard(mid)


async def _sync_channel_pin_message(
    client: Client,
    uid: str,
    entry: dict,
    forwarded_msg: Optional[Message] = None,
) -> Tuple[bool, str]:
    slot = get_channel_slot_for_id(uid)
    target_ch_id = get_channel_id_for_slot(slot)
    target_mid: Optional[int] = None
    if forwarded_msg is not None:
        f_chat, f_mid = _extract_forward_chat_and_msg_id(forwarded_msg)
        f_cid = getattr(f_chat, "id", None) if f_chat else None
        if f_cid in (CHANNEL_ID, CHANNEL_ID_2) and f_cid is not None:
            target_ch_id = f_cid
            target_mid = f_mid
        elif forwarded_msg.chat and forwarded_msg.chat.id in (CHANNEL_ID, CHANNEL_ID_2):
            target_ch_id = forwarded_msg.chat.id
            target_mid = forwarded_msg.id
    if target_ch_id is None:
        return False, "Channel ID not set"
    if not target_mid:
        return False, "No channel message found to edit"

    new_label = f"{entry['name']} [{uid}]"
    new_label_html = f"<code>{html.escape(str(entry['name']))}</code> [<code>{html.escape(str(uid))}</code>]"
    try:
        await client.edit_message_text(target_ch_id, target_mid, new_label_html)
        return True, f"Updated channel message #{target_mid} → {new_label}"
    except Exception as e:
        return False, f"Channel edit failed: {e}"


# ============================================================
# Admin Power JSON Store (Compressed, Minimal Keys Only)
# ============================================================
def remove_missing_msg_ids_from_record(unique_id: Optional[str], missing_ids: Set[int]) -> int:
    if not unique_id or not missing_ids:
        return 0
    slot, rec, d = find_record_across_stores(unique_id)
    if slot is None or rec is None:
        return 0
    recs = d.get("records", {})
    entry = _normalize_entry(unique_id, rec)
    old_ids = list(entry.get("message_ids") or [])
    new_ids = [mid for mid in old_ids if mid not in missing_ids]
    removed_count = len(old_ids) - len(new_ids)
    if removed_count > 0:
        entry["message_ids"] = new_ids
        recs[unique_id] = entry
        d["records"] = recs
        write_json_data_for_slot(d, slot)
        logger.info(
            "Auto-removed %s missing/deleted message ID(s) from record %s.",
            removed_count,
            unique_id,
        )
    return removed_count


# ============================================================
# Separate Broadcast Users JSON Store (Compressed)
# ============================================================
def ensure_users_file() -> None:
    if not USERS_FILE.exists():
        _atomic_write_json(USERS_FILE, [])


def read_users_data() -> List[int]:
    global MONGO_CACHE_USERS
    if not USE_LOCAL_JSON_DATA:
        if MONGO_CACHE_USERS is None:
            doc = _mongo_load_doc("users_data")
            raw_u = doc.get("u") if isinstance(doc, dict) and isinstance(doc.get("u"), list) else []
            MONGO_CACHE_USERS = [int(x) for x in raw_u if str(x).isdigit() and int(x) > 0]
        return list(MONGO_CACHE_USERS)
    ensure_users_file()
    try:
        raw = USERS_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return []
        parsed = json.loads(raw)
        if isinstance(parsed, dict) and isinstance(parsed.get("u"), list):
            parsed = parsed["u"]
        if not isinstance(parsed, list):
            return []
        clean_u: List[int] = []
        seen_u: Set[int] = set()
        for item in parsed:
            if isinstance(item, int) and item > 0 and item not in seen_u:
                seen_u.add(item)
                clean_u.append(item)
            elif isinstance(item, str) and item.strip().isdigit():
                val = int(item.strip())
                if val > 0 and val not in seen_u:
                    seen_u.add(val)
                    clean_u.append(val)
        return clean_u
    except Exception as e:
        logger.error("Error reading users_data.json (file not reset): %s", e)
        _backup_corrupt_file(USERS_FILE)
        return []


def write_users_data(user_ids: List[int]) -> None:
    global MONGO_CACHE_USERS
    clean_u: List[int] = []
    seen_u: Set[int] = set()
    for item in user_ids:
        if isinstance(item, int) and item > 0 and item not in seen_u:
            seen_u.add(item)
            clean_u.append(item)
    if USE_LOCAL_JSON_DATA:
        _atomic_write_json(USERS_FILE, clean_u)
        _mongo_save_doc("users_data", {"u": clean_u})
    else:
        MONGO_CACHE_USERS = clean_u
        _mongo_save_doc("users_data", {"u": clean_u})


def register_bot_user(user_id: Optional[int]) -> None:
    if not isinstance(user_id, int) or user_id <= 0:
        return
    if ap_is_banned(user_id):
        return
    users = read_users_data()
    if user_id not in users:
        users.append(user_id)
        write_users_data(users)


def build_ap_broadcast_menu() -> Tuple[str, InlineKeyboardMarkup]:
    users = read_users_data()
    kb = InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("📤 Send Broadcast", callback_data="ap|bc_send")],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>📢 Broadcast / Announcement</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Saved Users (<code>users_data.json</code>): {len(users)}</b>\n\n"
        "<b>Click Send Broadcast and send or forward any message to deliver to all saved users.</b>"
    )
    return text, kb


def ensure_admin_power_file() -> None:
    if not ADMIN_POWER_FILE.exists():
        _atomic_write_json(ADMIN_POWER_FILE, {})


def read_admin_power_data() -> dict:
    global MONGO_CACHE_AP
    if not USE_LOCAL_JSON_DATA:
        if MONGO_CACHE_AP is None:
            MONGO_CACHE_AP = _mongo_load_doc("admin_power") or {}
        return json.loads(json.dumps(MONGO_CACHE_AP))
    ensure_admin_power_file()
    try:
        raw = ADMIN_POWER_FILE.read_text(encoding="utf-8").strip()
        if not raw:
            return {}
        parsed = json.loads(raw)
        return parsed if isinstance(parsed, dict) else {}
    except Exception as e:
        logger.error("Error reading admin_power.json (file not reset): %s", e)
        _backup_corrupt_file(ADMIN_POWER_FILE)
        return {}


def write_admin_power_data(data: dict) -> None:
    if not isinstance(data, dict):
        return
    clean: dict = {}

    # Start message: sm = {"t": text, "a": True (only if True), "b": rows}
    raw_sm = data.get("sm")
    if isinstance(raw_sm, dict):
        sm_out: dict = {}
        t_val = raw_sm.get("t")
        if isinstance(t_val, str) and t_val.strip():
            sm_out["t"] = t_val.strip()
        if raw_sm.get("a") is True:
            sm_out["a"] = True
        raw_b = raw_sm.get("b")
        if isinstance(raw_b, list):
            clean_rows: List[List[List[str]]] = []
            for row in raw_b:
                if not isinstance(row, list):
                    continue
                clean_row: List[List[str]] = []
                for btn in row:
                    if (
                        isinstance(btn, list)
                        and len(btn) == 2
                        and isinstance(btn[0], str)
                        and isinstance(btn[1], str)
                        and btn[0].strip()
                        and btn[1].strip()
                    ):
                        clean_row.append([btn[0].strip(), btn[1].strip()])
                if clean_row:
                    clean_rows.append(clean_row)
            if clean_rows:
                sm_out["b"] = clean_rows
        if sm_out:
            clean["sm"] = sm_out

    # Global files: gf = {"u": up_msg_id, "d": down_msg_id}
    raw_gf = data.get("gf")
    if isinstance(raw_gf, dict):
        gf_out: dict = {}
        for k in ("u", "d"):
            v = raw_gf.get(k)
            if isinstance(v, int) and v > 0:
                gf_out[k] = v
        if gf_out:
            clean["gf"] = gf_out

    # Restrict forwarding: default ON (True), only save if False
    if data.get("r") is False:
        clean["r"] = False

    # Ban list: only save if non-empty
    raw_ban = data.get("ban")
    if isinstance(raw_ban, list):
        ban_clean: List[int] = []
        seen_ban: Set[int] = set()
        for uid in raw_ban:
            if isinstance(uid, int) and uid > 0 and uid not in seen_ban:
                seen_ban.add(uid)
                ban_clean.append(uid)
            elif isinstance(uid, str) and uid.strip().isdigit():
                val = int(uid.strip())
                if val > 0 and val not in seen_ban:
                    seen_ban.add(val)
                    ban_clean.append(val)
        if ban_clean:
            clean["ban"] = ban_clean

    # Auto delete seconds: default 0 (OFF), only save if > 0
    ad_val = data.get("ad")
    if isinstance(ad_val, int) and ad_val > 0:
        clean["ad"] = ad_val

    # Allow user overrides: all default ON (True), only save keys set to False
    raw_au = data.get("au")
    if isinstance(raw_au, dict):
        au_out: dict = {}
        for k in ("r", "ad", "io", "gf"):
            if raw_au.get(k) is False:
                au_out[k] = False
        if au_out:
            clean["au"] = au_out

    # Filter list hide toggle & button name: fl = {"on": True, "n": custom_name}
    raw_fl = data.get("fl")
    if isinstance(raw_fl, dict):
        fl_out: dict = {}
        if raw_fl.get("on") is True:
            fl_out["on"] = True
        fl_name = raw_fl.get("n")
        if isinstance(fl_name, str) and fl_name.strip():
            fl_out["n"] = fl_name.strip()
        if fl_out:
            clean["fl"] = fl_out

    # Group management: grp = {"c": [...], "b": [...]}
    raw_grp = data.get("grp")
    if isinstance(raw_grp, dict):
        grp_out: dict = {}
        for gk in ("c", "b"):
            raw_list = raw_grp.get(gk)
            if not isinstance(raw_list, list):
                continue
            g_clean: List[dict] = []
            g_seen: Set[int] = set()
            for g in raw_list:
                if not isinstance(g, dict):
                    continue
                gid = _parse_channel_id(g.get("id"))
                gname = str(g.get("n") or g.get("name") or "").strip()
                glink = str(g.get("l") or g.get("link") or "").strip()
                if gid is not None and gid not in g_seen:
                    g_seen.add(gid)
                    g_entry: dict = {"id": gid, "n": gname or str(gid)}
                    if glink:
                        g_entry["l"] = _normalize_url(glink)
                    g_clean.append(g_entry)
            if g_clean:
                grp_out[gk] = g_clean
        if grp_out:
            clean["grp"] = grp_out

    # Force sub channels: fs = [{"id": int, "n": str, "l": str}]
    raw_fs = data.get("fs")
    if isinstance(raw_fs, list):
        fs_clean: List[dict] = []
        seen_fs: Set[int] = set()
        for ch in raw_fs:
            if not isinstance(ch, dict):
                continue
            cid = _parse_channel_id(ch.get("id"))
            cname = str(ch.get("n") or ch.get("name") or "").strip()
            clink = str(ch.get("l") or ch.get("link") or "").strip()
            if cid is not None and cid not in seen_fs:
                seen_fs.add(cid)
                entry_fs: dict = {"id": cid, "n": cname or str(cid)}
                if clink:
                    entry_fs["l"] = _normalize_url(clink)
                fs_clean.append(entry_fs)
        if fs_clean:
            clean["fs"] = fs_clean

    global MONGO_CACHE_AP
    if USE_LOCAL_JSON_DATA:
        _atomic_write_json(ADMIN_POWER_FILE, clean)
        _mongo_save_doc("admin_power", clean)
    else:
        MONGO_CACHE_AP = clean
        _mongo_save_doc("admin_power", clean)


def ap_is_banned(user_id: Optional[int]) -> bool:
    if user_id is None:
        return False
    ap = read_admin_power_data()
    return user_id in (ap.get("ban") or [])


def ap_get_restrict() -> bool:
    ap = read_admin_power_data()
    return ap.get("r", True) is not False


def ap_get_auto_delete_seconds() -> int:
    ap = read_admin_power_data()
    v = ap.get("ad", 0)
    return v if isinstance(v, int) and v > 0 else 0


def ap_get_allow_user_flags() -> Dict[str, bool]:
    ap = read_admin_power_data()
    raw_au = ap.get("au") if isinstance(ap.get("au"), dict) else {}
    return {
        "r": raw_au.get("r", True) is not False,
        "ad": raw_au.get("ad", True) is not False,
        "io": raw_au.get("io", True) is not False,
        "gf": raw_au.get("gf", True) is not False,
    }


def ap_get_start_message_data() -> Tuple[Optional[str], bool, List[List[List[str]]]]:
    ap = read_admin_power_data()
    sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
    txt = sm.get("t") if isinstance(sm.get("t"), str) and sm.get("t").strip() else None
    send_allowed = sm.get("a") is True
    rows = sm.get("b") if isinstance(sm.get("b"), list) else []
    return txt, send_allowed, rows


def ap_get_global_file_id(pos: str) -> Optional[int]:
    ap = read_admin_power_data()
    gf = ap.get("gf") if isinstance(ap.get("gf"), dict) else {}
    key = "u" if pos == "up" else "d"
    val = gf.get(key)
    return val if isinstance(val, int) and val > 0 else None


def ap_get_filter_list_settings() -> Tuple[bool, str]:
    ap = read_admin_power_data()
    fl = ap.get("fl") if isinstance(ap.get("fl"), dict) else {}
    hide_on = fl.get("on") is True
    raw_name = fl.get("n")
    btn_name = raw_name.strip() if isinstance(raw_name, str) and raw_name.strip() else "View All List"
    return hide_on, btn_name


def ap_get_force_sub_channels() -> List[dict]:
    ap = read_admin_power_data()
    fs = ap.get("fs")
    return fs if isinstance(fs, list) else []


def parse_duration_to_seconds(raw: str) -> Optional[int]:
    txt = _normalize_digits(raw).strip().lower()
    if not txt:
        return None
    if txt in ("off", "0", "none", "disable"):
        return 0
    if txt.isdigit():
        val = int(txt)
        return val if val >= 0 else None
    pattern = re.findall(r"(\d+)\s*([dhms])", txt)
    if not pattern:
        return None
    matched_len = sum(len(n) + len(u) for n, u in pattern)
    compact_len = len(re.sub(r"\s+", "", txt))
    if matched_len != compact_len:
        return None
    mult = {"d": 86400, "h": 3600, "m": 60, "s": 1}
    total = 0
    for num_s, unit in pattern:
        total += int(num_s) * mult[unit]
    return total if total > 0 else None


def format_seconds_human(sec: int) -> str:
    if sec <= 0:
        return "OFF"
    parts: List[str] = []
    rem = sec
    for unit_s, label in ((86400, "d"), (3600, "h"), (60, "m"), (1, "s")):
        if rem >= unit_s:
            qty, rem = divmod(rem, unit_s)
            parts.append(f"{qty}{label}")
    return "".join(parts) or "0s"


def parse_start_buttons_input(raw_text: str) -> Tuple[bool, str, List[List[List[str]]]]:
    txt = raw_text.strip()
    if not txt:
        return False, "Empty input.", []
    # Split rows by newline or space-padded single '/' (so URLs like https://t.me/abc/def stay intact)
    raw_rows = re.split(r"\n+|\s+/(?!/)\s+", txt)
    rows: List[List[List[str]]] = []
    for r_str in raw_rows:
        r_str = r_str.strip()
        if not r_str:
            continue
        # Split same-row buttons by '//' that is NOT preceded by ':' (so https:// stays intact)
        raw_btns = re.split(r"(?<!:)//", r_str)
        row_btns: List[List[str]] = []
        for b_str in raw_btns:
            b_str = b_str.strip()
            if not b_str:
                continue
            if "=" not in b_str:
                return False, f"Missing '=' in button: {b_str}", []
            name_part, link_part = b_str.split("=", 1)
            b_name = name_part.strip()
            b_link = _normalize_url(link_part.strip())
            if not b_name or not b_link:
                return False, f"Invalid button name or link: {b_str}", []
            if not _is_url_target(b_link):
                return False, f"Invalid URL link: {link_part.strip()}", []
            row_btns.append([b_name, b_link])
        if row_btns:
            rows.append(row_btns)
    if not rows:
        return False, "No valid buttons found.", []
    return True, "", rows


def build_start_buttons_markup(rows: List[List[List[str]]]) -> Optional[InlineKeyboardMarkup]:
    kb_rows: List[List[InlineKeyboardButton]] = []
    for row in rows:
        if not isinstance(row, list):
            continue
        line: List[InlineKeyboardButton] = []
        for btn in row:
            if isinstance(btn, list) and len(btn) == 2 and btn[0] and btn[1]:
                line.append(InlineKeyboardButton(btn[0], url=btn[1]))
        if line:
            kb_rows.append(line)
    return InlineKeyboardMarkup(kb_rows) if kb_rows else None


def _extract_forward_chat_and_msg_id(msg: Message) -> Tuple[Optional[object], Optional[int]]:
    fwd_chat = getattr(msg, "forward_from_chat", None)
    fwd_mid = getattr(msg, "forward_from_message_id", None)
    if fwd_chat is not None or fwd_mid is not None:
        return fwd_chat, fwd_mid
    origin = getattr(msg, "forward_origin", None)
    if origin is not None:
        o_chat = getattr(origin, "chat", None)
        o_mid = getattr(origin, "message_id", None)
        if o_chat is not None or o_mid is not None:
            return o_chat, o_mid
    return None, None


def _message_has_media(msg: Optional[Message]) -> bool:
    if not msg:
        return False
    return bool(
        msg.photo
        or msg.video
        or msg.document
        or msg.sticker
        or msg.animation
        or msg.audio
        or msg.voice
        or msg.video_note
    )


def _message_has_caption_or_text(msg: Optional[Message]) -> bool:
    if not msg:
        return False
    if _message_has_media(msg):
        return bool((msg.caption or "").strip())
    return bool((msg.text or "").strip())


def _extract_html_caption_or_text(msg: Message) -> str:
    if msg.caption is not None and msg.caption != "":
        cap_html = getattr(msg.caption, "html", None)
        return str(cap_html) if cap_html else str(msg.caption)
    if msg.text is not None and msg.text != "":
        txt_html = getattr(msg.text, "html", None)
        return str(txt_html) if txt_html else str(msg.text)
    return ""


async def get_unjoined_force_sub_channels(
    client: Client, user_id: int
) -> List[dict]:
    channels = ap_get_force_sub_channels()
    if not channels:
        return []
    unjoined: List[dict] = []
    for ch in channels:
        cid = _parse_channel_id(ch.get("id"))
        if cid is None:
            continue
        try:
            member = await client.get_chat_member(cid, user_id)
            if member.status in (
                ChatMemberStatus.BANNED,
                ChatMemberStatus.LEFT,
            ):
                unjoined.append(ch)
        except RPCError as e:
            err_s = str(e).upper()
            if "USER_NOT_PARTICIPANT" in err_s or "PARTICIPANT_ID_INVALID" in err_s:
                unjoined.append(ch)
            else:
                logger.warning("Force sub check error for chat=%s user=%s: %s", cid, user_id, e)
                unjoined.append(ch)
        except Exception as e:
            logger.warning("Force sub unexpected error for chat=%s user=%s: %s", cid, user_id, e)
            unjoined.append(ch)
    return unjoined


async def send_force_sub_prompt(
    client: Client,
    chat_id: int,
    unjoined: List[dict],
    is_edit: bool = False,
    msg_obj: Optional[Message] = None,
    payload: Optional[str] = None,
    user_id: Optional[int] = None,
) -> None:
    if user_id is not None and payload is not None:
        st_fs = get_state(user_id)
        st_fs["pending_fsub_payload"] = payload
    rows: List[List[InlineKeyboardButton]] = []
    for ch in unjoined:
        name = str(ch.get("n") or ch.get("id") or "Channel")
        link = str(ch.get("l") or "").strip()
        if link:
            rows.append([InlineKeyboardButton(f"📢 Join {name}", url=_normalize_url(link))])
    rows.append([InlineKeyboardButton("🔄 Check Joined", callback_data="fsub_chk")])
    txt = (
        "<b>⚠️ You must join the required channel(s) below to use this bot.</b>\n\n"
        "<b>After joining, click 'Check Joined' or send /start again.</b>"
    )
    if is_edit and msg_obj is not None:
        await safe_edit_message(msg_obj, txt, InlineKeyboardMarkup(rows))
    else:
        await client.send_message(chat_id, txt, reply_markup=InlineKeyboardMarkup(rows))


async def _delete_messages_after_delay(
    client: Client, chat_id: int, message_ids: List[int], delay: float
) -> None:
    if delay > 0:
        await asyncio.sleep(delay)
    clean_ids = [mid for mid in message_ids if isinstance(mid, int) and mid > 0]
    for i in range(0, len(clean_ids), 100):
        chunk = clean_ids[i : i + 100]
        try:
            await client.delete_messages(chat_id, chunk)
        except Exception as e:
            logger.debug("Auto-delete chunk skipped: %s", e)


async def send_admin_start_message_if_needed(
    client: Client, chat_id: int, is_allowed: bool
) -> bool:
    txt, send_allowed, btn_rows = ap_get_start_message_data()
    hide_fl, fl_btn_name = ap_get_filter_list_settings()
    should_send_sm = bool(txt or btn_rows) and (not is_allowed or send_allowed)
    if not should_send_sm and not hide_fl:
        return False

    kb_rows: List[List[InlineKeyboardButton]] = []
    if should_send_sm:
        for row in btn_rows:
            if not isinstance(row, list):
                continue
            line: List[InlineKeyboardButton] = []
            for btn in row:
                if isinstance(btn, list) and len(btn) == 2 and btn[0] and btn[1]:
                    line.append(InlineKeyboardButton(btn[0], url=btn[1]))
            if line:
                kb_rows.append(line)
    if hide_fl:
        kb_rows.append(
            [InlineKeyboardButton(fl_btn_name, callback_data="ap_view_all_list")]
        )
    markup = InlineKeyboardMarkup(kb_rows) if kb_rows else None
    send_text = f"<b>{html.escape(txt)}</b>" if (should_send_sm and txt) else "<b>Welcome!</b>"
    await client.send_message(chat_id, send_text, reply_markup=markup)
    return True


def ap_get_groups() -> Tuple[List[dict], List[dict]]:
    ap = read_admin_power_data()
    grp = ap.get("grp") if isinstance(ap.get("grp"), dict) else {}
    c_list = grp.get("c") if isinstance(grp.get("c"), list) else []
    b_list = grp.get("b") if isinstance(grp.get("b"), list) else []
    return list(c_list), list(b_list)


def ap_is_group_connected(chat_id: Optional[int]) -> bool:
    if chat_id is None:
        return False
    c_list, b_list = ap_get_groups()
    if any(_parse_channel_id(g.get("id")) == chat_id for g in b_list):
        return False
    return any(_parse_channel_id(g.get("id")) == chat_id for g in c_list)


def ap_is_group_blocked(chat_id: Optional[int]) -> bool:
    if chat_id is None:
        return False
    _, b_list = ap_get_groups()
    return any(_parse_channel_id(g.get("id")) == chat_id for g in b_list)


def ap_set_group_status(chat_id: int, name: str, link: str, status: str) -> None:
    # status: "c" (connect), "b" (block), "d" (delete from both)
    ap = read_admin_power_data()
    grp = ap.get("grp") if isinstance(ap.get("grp"), dict) else {}
    c_list = [g for g in (grp.get("c") or []) if _parse_channel_id(g.get("id")) != chat_id]
    b_list = [g for g in (grp.get("b") or []) if _parse_channel_id(g.get("id")) != chat_id]
    entry: dict = {"id": chat_id, "n": (name or str(chat_id)).strip()}
    if link and link.strip():
        entry["l"] = _normalize_url(link.strip())
    if status == "c":
        c_list.append(entry)
    elif status == "b":
        b_list.append(entry)
    new_grp: dict = {}
    if c_list:
        new_grp["c"] = c_list
    if b_list:
        new_grp["b"] = b_list
    if new_grp:
        ap["grp"] = new_grp
    else:
        ap.pop("grp", None)
    write_admin_power_data(ap)


async def fetch_group_details_text(client: Client, chat_id: int, fallback_name: str = "", fallback_link: str = "") -> str:
    g_name = fallback_name or str(chat_id)
    g_link = fallback_link or "Not Available"
    owner_name = "Unknown"
    owner_uname = "No Username"
    owner_id = "Unknown"
    try:
        ch = await client.get_chat(chat_id)
        g_name = str(getattr(ch, "title", None) or g_name)
        if getattr(ch, "username", None):
            g_link = f"https://t.me/{ch.username}"
        elif getattr(ch, "invite_link", None):
            g_link = str(ch.invite_link)
    except Exception as e:
        logger.debug("fetch_group_details get_chat failed for %s: %s", chat_id, e)

    admins_lines: List[str] = []
    try:
        async for member in client.get_chat_members(chat_id, filter=ChatMembersFilter.ADMINISTRATORS):
            if not member or not member.user:
                continue
            u_uname, u_name, u_id = _format_user_identity(member.user)
            if member.status == ChatMemberStatus.OWNER:
                owner_uname, owner_name, owner_id = u_uname, u_name, u_id
            elif member.status == ChatMemberStatus.ADMINISTRATOR and not member.user.is_bot:
                admins_lines.append(
                    f"<b>  - {html.escape(u_name)} ({html.escape(u_uname)}) | ID: <code>{html.escape(u_id)}</code></b>"
                )
    except Exception as e:
        logger.warning("fetch_group_details members failed for %s: %s", chat_id, e)

    admins_block = ""
    if admins_lines:
        admins_block = "\n<b>• Admins:</b>\n" + "\n".join(admins_lines)
    else:
        admins_block = "\n<b>• Admins: None (or only bots)</b>"

    return (
        "<b>👥 Group Details</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Group Name: {html.escape(g_name)}</b>\n"
        f"<b>• Group ID: <code>{chat_id}</code></b>\n"
        f"<b>• Group Link: {html.escape(g_link)}</b>\n"
        f"<b>• Owner Name: {html.escape(owner_name)}</b>\n"
        f"<b>• Owner Username: {html.escape(owner_uname)}</b>\n"
        f"<b>• Owner ID: <code>{html.escape(owner_id)}</code></b>"
        f"{admins_block}"
    )


def build_ap_group_detail_menu() -> Tuple[str, InlineKeyboardMarkup]:
    c_list, b_list = ap_get_groups()
    kb = InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("➕ Add Group", callback_data="ap|gd_add")],
            [
                InlineKeyboardButton(
                    f"📋 Group List ({len(c_list)})", callback_data="ap|gd_list"
                )
            ],
            [
                InlineKeyboardButton(
                    f"🚫 Block Group List ({len(b_list)})", callback_data="ap|gd_blist"
                )
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>👥 Group Detail</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Connected Groups: {len(c_list)}</b>\n"
        f"<b>• Blocked Groups: {len(b_list)}</b>"
    )
    return text, kb


def build_admin_power_main_menu() -> Tuple[str, InlineKeyboardMarkup]:
    ap = read_admin_power_data()
    restrict_on = ap.get("r", True) is not False
    ad_sec = ap.get("ad", 0) if isinstance(ap.get("ad"), int) else 0
    ad_lbl = format_seconds_human(ad_sec)
    ban_cnt = len(ap.get("ban") or [])
    fs_cnt = len(ap.get("fs") or [])
    kb = InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("💬 Start Message", callback_data="ap|sm")],
            [InlineKeyboardButton("📦 Global Files", callback_data="ap|gf")],
            [
                InlineKeyboardButton(
                    f"🔒 Restrict: {'ON' if restrict_on else 'OFF'}",
                    callback_data="ap|r_tog",
                )
            ],
            [
                InlineKeyboardButton("🚫 Ban", callback_data="ap|ban"),
                InlineKeyboardButton("✅ Unban", callback_data="ap|unban"),
            ],
            [
                InlineKeyboardButton(
                    f"⏱ Auto Delete: {ad_lbl}",
                    callback_data="ap|ad",
                )
            ],
            [InlineKeyboardButton("👑 Allow User", callback_data="ap|au")],
            [
                InlineKeyboardButton(
                    f"📢 Force Sub Change ({fs_cnt})",
                    callback_data="ap|fs",
                )
            ],
            [
                InlineKeyboardButton(
                    "📂 Filter List",
                    callback_data="ap|fl",
                )
            ],
            [
                InlineKeyboardButton(
                    "📢 Broadcast",
                    callback_data="ap|bc",
                )
            ],
            [
                InlineKeyboardButton(
                    "👥 Group Detail",
                    callback_data="ap|gd",
                )
            ],
        ]
    )
    text = (
        "<b>⚡ Admin Power Panel</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Restrict Forwarding: {'ON' if restrict_on else 'OFF'}</b>\n"
        f"<b>• Auto Delete: {ad_lbl}</b>\n"
        f"<b>• Banned Users: {ban_cnt}</b>\n"
        f"<b>• Force Sub Channels: {fs_cnt}</b>\n\n"
        "<b>Send /admin_power or another command to exit this mode.</b>"
    )
    return text, kb


def build_ap_start_msg_menu() -> Tuple[str, InlineKeyboardMarkup]:
    txt, send_allowed, btn_rows = ap_get_start_message_data()
    btn_count = sum(len(r) for r in btn_rows)
    kb = InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("➕ Add New Start Message", callback_data="ap|sm_add")],
            [InlineKeyboardButton("👁 View Start Message", callback_data="ap|sm_view")],
            [
                InlineKeyboardButton(
                    f"👑 Send to Allowed: {'ON' if send_allowed else 'OFF'}",
                    callback_data="ap|sm_allow_tog",
                )
            ],
            [InlineKeyboardButton("➕ Add Button", callback_data="ap|sm_badd")],
            [
                InlineKeyboardButton(
                    f"👁 View Button ({btn_count})", callback_data="ap|sm_bview"
                )
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    status_txt = "Set" if txt else "Not Set"
    text = (
        "<b>💬 Start Message Settings</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Start Message: {status_txt}</b>\n"
        f"<b>• Send to Allowed Users: {'ON' if send_allowed else 'OFF'}</b>\n"
        f"<b>• Saved Buttons: {btn_count}</b>"
    )
    return text, kb


def build_ap_global_files_menu() -> Tuple[str, InlineKeyboardMarkup]:
    up_id = ap_get_global_file_id("up")
    dn_id = ap_get_global_file_id("down")
    kb = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton("⬆️ Save Up", callback_data="ap|gf_save|up"),
                InlineKeyboardButton("⬇️ Save Down", callback_data="ap|gf_save|down"),
            ],
            [
                InlineKeyboardButton("✏️ Edit Up", callback_data="ap|gf_edit|up"),
                InlineKeyboardButton("✏️ Edit Down", callback_data="ap|gf_edit|down"),
            ],
            [
                InlineKeyboardButton("🗑 Delete Up", callback_data="ap|gf_del|up"),
                InlineKeyboardButton("🗑 Delete Down", callback_data="ap|gf_del|down"),
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>📦 Global Files Settings</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Up Message ID: {up_id if up_id else 'Not Set'}</b>\n"
        f"<b>• Down Message ID: {dn_id if dn_id else 'Not Set'}</b>"
    )
    return text, kb


def build_ap_auto_delete_menu() -> Tuple[str, InlineKeyboardMarkup]:
    cur_sec = ap_get_auto_delete_seconds()
    cur_lbl = format_seconds_human(cur_sec)
    kb = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton("15m", callback_data="ap|ad_set|900"),
                InlineKeyboardButton("30m", callback_data="ap|ad_set|1800"),
                InlineKeyboardButton("1h", callback_data="ap|ad_set|3600"),
            ],
            [
                InlineKeyboardButton("1d", callback_data="ap|ad_set|86400"),
                InlineKeyboardButton("7d", callback_data="ap|ad_set|604800"),
                InlineKeyboardButton("OFF", callback_data="ap|ad_set|0"),
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>⏱ Auto Delete Settings</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Current: {cur_lbl}</b>\n\n"
        "<b>Select a button below or send a custom time message (e.g. <code>3m</code>, <code>1h3m</code>, <code>5s</code>).</b>"
    )
    return text, kb


def build_ap_allow_user_menu() -> Tuple[str, InlineKeyboardMarkup]:
    au = ap_get_allow_user_flags()
    kb = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton(
                    f"🔒 Restrict Bypass: {'ON' if au['r'] else 'OFF'}",
                    callback_data="ap|au_tog|r",
                )
            ],
            [
                InlineKeyboardButton(
                    f"⏱ Auto Delete Bypass: {'ON' if au['ad'] else 'OFF'}",
                    callback_data="ap|au_tog|ad",
                )
            ],
            [
                InlineKeyboardButton(
                    f"💬 ID Open Message Hide: {'ON' if au['io'] else 'OFF'}",
                    callback_data="ap|au_tog|io",
                )
            ],
            [
                InlineKeyboardButton(
                    f"📦 Global Files Hide: {'ON' if au['gf'] else 'OFF'}",
                    callback_data="ap|au_tog|gf",
                )
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>👑 Allow User Settings</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        "<b>When ON, allowed users bypass Restrict/Auto-Delete and do not receive ID Open Message / Global Files.</b>\n"
        "<b>When OFF, allowed users are treated the same as regular users for that option.</b>"
    )
    return text, kb


def build_ap_filter_list_menu() -> Tuple[str, InlineKeyboardMarkup]:
    hide_on, btn_name = ap_get_filter_list_settings()
    kb = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton(
                    f"📂 Hide Filter List on /start: {'ON' if hide_on else 'OFF'}",
                    callback_data="ap|fl_tog",
                )
            ],
            [
                InlineKeyboardButton(
                    "✏️ Change Button Name", callback_data="ap|fl_name"
                )
            ],
            [
                InlineKeyboardButton(
                    "👁 View Button Name", callback_data="ap|fl_vname"
                )
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>📂 Filter List Settings</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Hide Filter List on /start: {'ON' if hide_on else 'OFF'}</b>\n"
        f"<b>• Button Name: {html.escape(btn_name)}</b>\n\n"
        "<b>When ON, /start sends only the Start Message with a button to open the Filter List.</b>"
    )
    return text, kb


def build_ap_force_sub_menu() -> Tuple[str, InlineKeyboardMarkup]:
    channels = ap_get_force_sub_channels()
    kb = InlineKeyboardMarkup(
        [
            [InlineKeyboardButton("➕ Add New Channel", callback_data="ap|fs_add")],
            [
                InlineKeyboardButton(
                    f"👁 View Save Channel ({len(channels)})",
                    callback_data="ap|fs_view",
                )
            ],
            [InlineKeyboardButton("🔙 Back", callback_data="ap|main")],
        ]
    )
    text = (
        "<b>📢 Force Sub Change</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Saved Channels: {len(channels)}</b>"
    )
    return text, kb


async def build_ap_gf_edit_menu(
    client: Client, pos: str
) -> Tuple[Optional[str], Optional[InlineKeyboardMarkup]]:
    mid = ap_get_global_file_id(pos)
    label = "Up" if pos == "up" else "Down"
    if not mid:
        return None, None
    if LOG_CHANNEL_ID is None:
        return (
            "<b>❌ LOG_CHANNEL_ID is not configured in config.json.</b>",
            InlineKeyboardMarkup(
                [[InlineKeyboardButton("🔙 Back", callback_data="ap|gf")]]
            ),
        )
    try:
        msg = await client.get_messages(LOG_CHANNEL_ID, mid)
    except Exception as e:
        return (
            f"<b>⚠️ Failed to fetch {label} message #{mid} from Log Channel: {html.escape(str(e))}</b>",
            InlineKeyboardMarkup(
                [[InlineKeyboardButton("🔙 Back", callback_data="ap|gf")]]
            ),
        )
    if not msg or getattr(msg, "empty", False):
        return (
            f"<b>⚠️ Saved {label} message #{mid} was deleted or not found in Log Channel.</b>",
            InlineKeyboardMarkup(
                [[InlineKeyboardButton("🔙 Back", callback_data="ap|gf")]]
            ),
        )

    has_media = _message_has_media(msg)
    has_cap = _message_has_caption_or_text(msg)
    rows: List[List[InlineKeyboardButton]] = []
    if has_media:
        rows.append(
            [
                InlineKeyboardButton(
                    "🖼 Change Media", callback_data=f"ap|gfe_media|{pos}"
                ),
                InlineKeyboardButton(
                    "🗑 Delete Media", callback_data=f"ap|gfe_delmedia|{pos}"
                ),
            ]
        )
    else:
        rows.append(
            [
                InlineKeyboardButton(
                    "🖼 Add Media", callback_data=f"ap|gfe_media|{pos}"
                )
            ]
        )

    if has_cap:
        rows.append(
            [
                InlineKeyboardButton(
                    "📝 Change Caption", callback_data=f"ap|gfe_cap|{pos}"
                ),
                InlineKeyboardButton(
                    "🗑 Delete Caption", callback_data=f"ap|gfe_delcap|{pos}"
                ),
            ]
        )
    else:
        rows.append(
            [
                InlineKeyboardButton(
                    "📝 Add Caption", callback_data=f"ap|gfe_cap|{pos}"
                )
            ]
        )

    rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|gf")])
    txt = (
        f"<b>✏️ Edit Global File ({label})</b>\n"
        f"<b>{SEP_LINE}</b>\n"
        f"<b>• Message ID: <code>{mid}</code></b>\n"
        f"<b>• Has Media: {'Yes' if has_media else 'No'}</b>\n"
        f"<b>• Has Caption/Text: {'Yes' if has_cap else 'No'}</b>"
    )
    return txt, InlineKeyboardMarkup(rows)


def build_command_list_text() -> str:
    return (
        "<b>Commands List</b>\n"
        "<b>• /start — Buttons list</b>\n"
        "<b>• /commands — Commands list</b>\n"
        "<b>• /create_id — Create new ID &amp; pin in channel</b>\n"
        "<b>• /edit_id — Edit ID name &amp; channel message IDs</b>\n"
        "<b>• /delete — Toggle ID delete mode</b>\n"
        "<b>• /filter — Filter button builder &amp; editor</b>\n"
        "<b>• /admin_power — Admin power &amp; bot control panel</b>"
    )


CONFIG = load_or_create_config()
if USE_LOCAL_JSON_DATA:
    ensure_data_file(1)
    ensure_data_file(2)
    ensure_filter_file()
    ensure_admin_power_file()
    ensure_users_file()

BOT_TOKEN: str = str(CONFIG.get("bot_token") or "").strip()
BOT_TOKEN_2: str = str(CONFIG.get("bot_token_2") or "").strip()
CHANNEL_ID: Optional[int] = _parse_channel_id(CONFIG.get("channel_id"))
CHANNEL_ID_2: Optional[int] = _parse_channel_id(CONFIG.get("channel_id_2"))
LOG_CHANNEL_ID: Optional[int] = _parse_channel_id(CONFIG.get("log_channel_id"))
API_ID: object = CONFIG.get("api_id", 6)
API_HASH: str = str(CONFIG.get("api_hash") or "eb06d4abfb49dc3eeb1aeb98ae0f581e")
MONGO_URI: str = str(CONFIG.get("mongo_uri") or "").strip()
DB_NAME: str = str(CONFIG.get("db_name") or "").strip()

RENDER_EXTERNAL_HOSTNAME = os.environ.get("RENDER_EXTERNAL_HOSTNAME")
_port_env = os.environ.get("PORT")
PORT: int = int(_port_env) if (_port_env and _port_env.isdigit()) else 8080

init_mongodb_and_sync(MONGO_URI, DB_NAME)

# --- Flask Web Server (Active ONLY when USE_CONFIG_JSON_MODE is False / ENV mode) ---
app_flask = None
if not USE_CONFIG_JSON_MODE and Flask is not None:
    app_flask = Flask(__name__)

    @app_flask.route('/')
    def home():
        html_content = """
    <!DOCTYPE html>
    <html lang="en">
    <head>
        <meta charset="UTF-8">
        <meta name="viewport" content="width=device-width, initial-scale=1.0">
        <title>Bot Status</title>
        <style>
            body {
                font-family: Arial, sans-serif;
                background-color: #f0f2f5;
                color: #333;
                text-align: center;
                padding-top: 50px;
            }
            .container {
                background-color: #fff;
                padding: 30px;
                border-radius: 10px;
                box-shadow: 0 4px 8px rgba(0,0,0,0.1);
                display: inline-block;
            }
            h1 {
                color: #28a745;
            }
        </style>
    </head>
    <body>
        <div class="container">
            <h1>TA File Share Bot is running! ✅</h1>
            <p>This page confirms that the bot's web server is active.</p>
        </div>
    </body>
    </html>
    """
        return render_template_string(html_content)


# Render সার্ভারকে সচল রাখার জন্য একটি পিং পরিষেবা
def ping_service():
    if not RENDER_EXTERNAL_HOSTNAME:
        print("Render URL is not set. Ping service is disabled.")
        return
    if requests is None:
        print("requests library is not installed. Ping service is disabled.")
        return

    url = f"http://{RENDER_EXTERNAL_HOSTNAME}"
    while True:
        try:
            response = requests.get(url, timeout=10)
            print(f"Pinged {url} | Status Code: {response.status_code}")
        except requests.exceptions.RequestException as e:
            print(f"Error pinging {url}: {e}")
        time.sleep(600)


def start_env_web_and_ping_services() -> None:
    if USE_CONFIG_JSON_MODE:
        return
    if app_flask is not None:
        threading.Thread(
            target=lambda: app_flask.run(host="0.0.0.0", port=PORT, use_reloader=False),
            daemon=True,
        ).start()
        logger.info("Flask web server started on port %s", PORT)
    threading.Thread(target=ping_service, daemon=True).start()
_raw_allowed = CONFIG.get("allowed_users")
ALLOWED_USERS: Set[int] = (
    {int(u) for u in _raw_allowed if str(u).isdigit()}
    if isinstance(_raw_allowed, list)
    else set()
)

USER_STATES: Dict[int, dict] = {}
BOT_USERNAME: Optional[str] = None
BOT2_USERNAME: Optional[str] = None
BOT_ME_ID: Optional[int] = None
CHANNEL_IS_ADMIN: Optional[bool] = None
ADMIN_WATCH_TASK: Optional[asyncio.Task] = None
RECENT_PIN_SERVICE_IDS: Set[int] = set()


def is_authorized(user_id: Optional[int]) -> bool:
    return user_id is not None and user_id in ALLOWED_USERS


async def send_non_allowed_user_log(
    log_client: Client,
    user: Optional[object],
    event_type: str,
    details: str,
) -> None:
    if LOG_CHANNEL_ID is None:
        return
    uid_int = getattr(user, "id", None)
    if uid_int is not None and uid_int in ALLOWED_USERS:
        return
    uname_str, full_name, uid_str = _format_user_identity(user)
    msg = (
        f"<b>📝 Non-Allowed User Log</b>\n"
        f"<b>• Event: {html.escape(event_type)}</b>\n"
        f"<b>• Username: {html.escape(uname_str)}</b>\n"
        f"<b>• Name: {html.escape(full_name)}</b>\n"
        f"<b>• User ID: <code>{html.escape(uid_str)}</code></b>\n"
        f"<b>• Details: {html.escape(details)}</b>"
    )
    try:
        await log_client.send_message(LOG_CHANNEL_ID, msg)
    except Exception as e:
        logger.debug("Failed to send log to LOG_CHANNEL_ID=%s: %s", LOG_CHANNEL_ID, e)


def get_state(user_id: int) -> dict:
    return USER_STATES.setdefault(
        user_id,
        {
            "creating_id": False,
            "creating_id_mode": False,
            "creating_id_slot": 1,
            "edit_id": None,
            "edit_page": 0,
            "edit_jump": 1,
            "filter_jump": 1,
            "edit_step": None,
            "edit_forwarded_msg": None,
            "edit_pending_new_name": None,
            "delete_mode": False,
            "filter_mode": False,
            "filter_edit_path": None,
            "filter_edit_meta": None,
            "filter_edit_step": None,
            "search_mode": None,
            "last_search_query": "",
            "awaiting_channel_id": False,
            "admin_power_mode": False,
            "ap_step": None,
            "ap_gf_pos": None,
            "ap_fs_pending": None,
            "search_root_path": None,
            "search_root_page": 0,
            "nav_pages": {},
            "pending_fsub_payload": None,
        },
    )


def has_any_command_mode(st: dict) -> bool:
    return bool(
        st.get("creating_id")
        or st.get("creating_id_mode")
        or st.get("delete_mode")
        or st.get("edit_step")
        or st.get("filter_mode")
        or st.get("filter_edit_step")
        or st.get("search_mode")
        or st.get("awaiting_channel_id")
        or st.get("admin_power_mode")
        or st.get("ap_step")
    )


def reset_all_command_modes(st: dict) -> None:
    st["creating_id"] = False
    st["creating_id_mode"] = False
    st["delete_mode"] = False
    st["edit_step"] = None
    st["edit_forwarded_msg"] = None
    st["edit_pending_new_name"] = None
    st["filter_mode"] = False
    st["filter_edit_step"] = None
    st["filter_edit_path"] = None
    st["filter_edit_meta"] = None
    st["search_mode"] = None
    st["awaiting_channel_id"] = False
    st["admin_power_mode"] = False
    st["ap_step"] = None
    st["ap_gf_pos"] = None
    st["ap_fs_pending"] = None


if not BOT_TOKEN:
    logger.error("BOT_TOKEN not found.")
    sys.exit(1)

app = Client(
    name=str(BASE_DIR / "media_compact_id_bot_session"),
    api_id=API_ID,
    api_hash=API_HASH,
    bot_token=BOT_TOKEN,
    parse_mode=ParseMode.HTML,
)

sender_app: Optional[Client] = (
    Client(
        name=str(BASE_DIR / "media_compact_id_sender_bot_session"),
        api_id=API_ID,
        api_hash=API_HASH,
        bot_token=BOT_TOKEN_2,
        parse_mode=ParseMode.HTML,
    )
    if BOT_TOKEN_2
    else None
)


async def ensure_bot_username(client: Client) -> str:
    global BOT_USERNAME, BOT2_USERNAME, BOT_ME_ID
    if client is sender_app:
        if not BOT2_USERNAME:
            me = await client.get_me()
            BOT2_USERNAME = (me.username or "").lstrip("@")
        return BOT2_USERNAME
    if not BOT_USERNAME or BOT_ME_ID is None:
        me = await client.get_me()
        BOT_USERNAME = (me.username or "").lstrip("@")
        BOT_ME_ID = me.id
    return BOT_USERNAME


async def check_channel_is_admin(client: Client) -> Tuple[bool, str]:
    global CHANNEL_IS_ADMIN
    if CHANNEL_ID is None:
        CHANNEL_IS_ADMIN = False
        return False, "<b>Channel ID is not configured.</b>"
    try:
        me = await client.get_me()
        member = await client.get_chat_member(CHANNEL_ID, me.id)
        is_adm = member.status in (
            ChatMemberStatus.ADMINISTRATOR,
            ChatMemberStatus.OWNER,
        )
        CHANNEL_IS_ADMIN = is_adm
        if is_adm:
            return True, f"<b>✅ Bot is an Admin in Channel {CHANNEL_ID}.</b>"
        return (
            False,
            f"<b>⚠️ Bot is not an Admin in Channel {CHANNEL_ID} yet!</b>\n"
            "<b>Please add the bot as an Admin in Channel Settings &gt; Administrators.</b>",
        )
    except Exception as e:
        # Fallback to native Telegram Bot API getChatMember (bypasses Pyrogram empty peer cache on Render!)
        try:
            me = await client.get_me()
            bot_tok = BOT_TOKEN_2 if (sender_app is not None and client is sender_app) else BOT_TOKEN
            status_str = await _native_bot_api_get_chat_member_status(bot_tok, CHANNEL_ID, me.id)
            if status_str in ("administrator", "creator"):
                CHANNEL_IS_ADMIN = True
                return True, f"<b>✅ Bot is an Admin in Channel {CHANNEL_ID}.</b>"
            if status_str:
                CHANNEL_IS_ADMIN = False
                return (
                    False,
                    f"<b>⚠️ Bot is not an Admin in Channel {CHANNEL_ID} yet!</b>\n"
                    "<b>Please add the bot as an Admin in Channel Settings &gt; Administrators.</b>",
                )
        except Exception:
            pass
        CHANNEL_IS_ADMIN = False
        return (
            False,
            f"<b>⚠️ Unable to check Channel {CHANNEL_ID}: {html.escape(str(e))}</b>\n"
            "<b>Please add the bot to the channel and promote it to Admin.</b>",
        )


async def notify_allowed_users(client: Client, text: str) -> None:
    for uid in sorted(ALLOWED_USERS):
        try:
            await client.send_message(uid, text)
        except Exception:
            pass


async def _watch_channel_admin_loop(client: Client) -> None:
    global CHANNEL_IS_ADMIN
    while True:
        await asyncio.sleep(10)
        if CHANNEL_ID is None:
            continue
        prev = CHANNEL_IS_ADMIN
        now_ok, _ = await check_channel_is_admin(client)
        if prev is False and now_ok is True:
            await notify_allowed_users(
                client,
                f"<b>✅ Bot has been promoted to Admin in Channel {CHANNEL_ID}!</b>",
            )


# ============================================================
# Channel Forwarding via Bot 2 (Skip Missing/Deleted Messages Silently)
# ============================================================
_BOT_API_SESSION = None


def _get_bot_api_session():
    global _BOT_API_SESSION
    if requests is None:
        return None
    if _BOT_API_SESSION is None:
        sess = requests.Session()
        try:
            from requests.adapters import HTTPAdapter
            adapter = HTTPAdapter(pool_connections=10, pool_maxsize=10)
            sess.mount("https://", adapter)
        except Exception:
            pass
        _BOT_API_SESSION = sess
    return _BOT_API_SESSION


async def _native_bot_api_get_chat_member_status(
    token: str, chat_id: int, user_id: int
) -> Optional[str]:
    sess = _get_bot_api_session()
    if sess is None or not token:
        return None
    url = f"https://api.telegram.org/bot{token}/getChatMember"
    try:
        def _do_get():
            return sess.get(url, params={"chat_id": chat_id, "user_id": user_id}, timeout=10)
        resp = await asyncio.to_thread(_do_get)
        data = resp.json()
        if data.get("ok") and isinstance(data.get("result"), dict):
            return str(data["result"].get("status") or "").lower()
    except Exception as e:
        logger.debug("Bot API getChatMember error (%s, %s): %s", chat_id, user_id, e)
    return None


async def _native_bot_api_copy_message(
    forward_client: Client,
    chat_id: int,
    from_chat_id: int,
    message_id: int,
    protect_content: bool = False,
) -> Optional[int]:
    """
    Uses Telegram Bot API's native copyMessage endpoint over a persistent Keep-Alive
    HTTPS session (much faster, preserves custom video cover images, spoilers,
    captions, entities, and inline buttons identically on Render ENV and local config.json).
    """
    token = BOT_TOKEN_2 if (sender_app is not None and forward_client is sender_app) else BOT_TOKEN
    sess = _get_bot_api_session()
    if sess is not None and token:
        url = f"https://api.telegram.org/bot{token}/copyMessage"
        payload = {
            "chat_id": chat_id,
            "from_chat_id": from_chat_id,
            "message_id": message_id,
            "protect_content": bool(protect_content),
        }
        for attempt in range(2):
            try:
                def _do_post():
                    return sess.post(url, json=payload, timeout=15)
                resp = await asyncio.to_thread(_do_post)
                data = resp.json()
                if data.get("ok") and isinstance(data.get("result"), dict):
                    return data["result"].get("message_id")
                if data.get("error_code") == 429:
                    retry_after = float((data.get("parameters") or {}).get("retry_after") or 1.0)
                    await asyncio.sleep(min(retry_after, 10.0))
                    continue
                desc = str(data.get("description") or "")
                if "message to copy not found" in desc.lower() or "message_id_invalid" in desc.lower():
                    logger.debug("Bot API copyMessage skipped missing msg_id=%s: %s", message_id, desc)
                    return None
                logger.warning("Bot API copyMessage failed msg_id=%s: %s", message_id, desc)
                break
            except Exception as e:
                logger.warning("Bot API copyMessage request error msg_id=%s: %s", message_id, e)
                break
    # Fallback to Pyrogram copy_message
    copied = await forward_client.copy_message(
        chat_id=chat_id,
        from_chat_id=from_chat_id,
        message_id=message_id,
        protect_content=protect_content,
    )
    if copied and getattr(copied, "id", None) and not getattr(copied, "empty", False):
        return copied.id
    return None


async def _restore_pyrogram_peers_from_mongo(client: Client, doc_key: str) -> int:
    doc = _mongo_load_doc(doc_key)
    if not isinstance(doc, dict):
        return 0
    rows = doc.get("p")
    if not isinstance(rows, list) or not rows:
        return 0
    valid_tuples = []
    for r in rows:
        if isinstance(r, list) and len(r) == 5:
            valid_tuples.append((r[0], r[1], r[2], r[3], r[4]))
    if not valid_tuples:
        return 0
    try:
        await client.storage.update_peers(valid_tuples)
        await client.storage.save()
        logger.info("Restored %s Pyrogram peer(s) from MongoDB (%s).", len(valid_tuples), doc_key)
        return len(valid_tuples)
    except Exception as e:
        logger.warning("Failed to restore Pyrogram peers (%s): %s", doc_key, e)
        return 0


def _save_pyrogram_peers_to_mongo(client: Client, doc_key: str) -> int:
    if not MONGO_CONNECTED or MONGO_COL is None:
        return 0
    try:
        conn = getattr(client.storage, "conn", None)
        if conn is None:
            return 0
        cur = conn.execute(
            "SELECT id, access_hash, type, username, phone_number FROM peers "
            "WHERE type IN ('channel', 'supergroup', 'group')"
        )
        rows = [[r[0], r[1], r[2], r[3], r[4]] for r in cur.fetchall()]
        if rows:
            _mongo_save_doc(doc_key, {"p": rows})
            return len(rows)
    except Exception as e:
        logger.debug("Failed to save Pyrogram peers (%s): %s", doc_key, e)
    return 0


async def warmup_all_peers(bot1: Client, bot2: Optional[Client]) -> None:
    """
    On Render/Koyeb (fresh ephemeral filesystem on every deploy), Pyrogram starts
    with an empty peer cache. Warm up all known channels and groups immediately on
    startup so bots auto-connect without needing to be re-added as admin.
    """
    target_ids: Set[int] = set()
    for cid in (CHANNEL_ID, CHANNEL_ID_2, LOG_CHANNEL_ID):
        if cid is not None:
            target_ids.add(cid)
    for ch in ap_get_force_sub_channels():
        cid = _parse_channel_id(ch.get("id"))
        if cid is not None:
            target_ids.add(cid)
    c_groups, b_groups = ap_get_groups()
    for g in c_groups + b_groups:
        gid = _parse_channel_id(g.get("id"))
        if gid is not None:
            target_ids.add(gid)

    for cl_name, cl in (("Bot 1", bot1), ("Bot 2", bot2)):
        if cl is None:
            continue
        for tid in sorted(target_ids):
            try:
                await cl.get_chat(tid)
                logger.debug("Warmed up peer %s on %s", tid, cl_name)
            except Exception as e:
                logger.debug("Peer warmup skipped for %s on %s: %s", tid, cl_name, e)


async def _forward_specific_msg_ids(
    forward_client: Client,
    target_user_id: int,
    display_name: str,
    ids_to_send: List[int],
    unique_id: Optional[str] = None,
) -> bool:
    slot = get_channel_slot_for_id(unique_id) if unique_id else 1
    source_ch_id = get_channel_id_for_slot(slot)
    if source_ch_id is None:
        await forward_client.send_message(
            target_user_id, f"<b>❌ Channel {slot:02d} ID is not set.</b>"
        )
        return False

    is_allowed_user = is_authorized(target_user_id)
    au_flags = ap_get_allow_user_flags()
    effective_restrict = False if (is_allowed_user and au_flags["r"]) else ap_get_restrict()
    effective_auto_delete = 0 if (is_allowed_user and au_flags["ad"]) else ap_get_auto_delete_seconds()
    show_id_open_msg = False if (is_allowed_user and au_flags["io"]) else True
    send_global_files = False if (is_allowed_user and au_flags["gf"]) else True

    sent_bot_msg_ids: List[int] = []

    ordered_ids = _clean_msg_ids_preserve_order(ids_to_send)
    if not ordered_ids:
        empty_msg = await forward_client.send_message(
            target_user_id,
            f"<b>✨ {html.escape(display_name)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            "<b>ℹ️ No channel messages found to forward.</b>",
            protect_content=effective_restrict,
        )
        if empty_msg and getattr(empty_msg, "id", None):
            sent_bot_msg_ids.append(empty_msg.id)
        if effective_auto_delete > 0 and sent_bot_msg_ids:
            asyncio.create_task(
                _delete_messages_after_delay(
                    forward_client, target_user_id, sent_bot_msg_ids, float(effective_auto_delete)
                )
            )
        return False

    if show_id_open_msg:
        ad_line = ""
        if effective_auto_delete > 0:
            ad_line = (
                f"\n<b>⚠️ Auto Delete: These messages will be automatically deleted after "
                f"{format_seconds_human(effective_auto_delete)}.</b>"
            )
        start_notice = await forward_client.send_message(
            target_user_id,
            f"<b>⏳ {html.escape(display_name)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            f"<b>📨 Forwarding {len(ordered_ids)} messages in serial order...</b>{ad_line}",
            protect_content=effective_restrict,
        )
        if start_notice and getattr(start_notice, "id", None):
            sent_bot_msg_ids.append(start_notice.id)

    # Global file UP (direct copy, NOT forward)
    if send_global_files and LOG_CHANNEL_ID is not None:
        up_mid = ap_get_global_file_id("up")
        if up_mid:
            try:
                copied_up_id = await _native_bot_api_copy_message(
                    forward_client,
                    chat_id=target_user_id,
                    from_chat_id=LOG_CHANNEL_ID,
                    message_id=up_mid,
                    protect_content=effective_restrict,
                )
                if copied_up_id:
                    sent_bot_msg_ids.append(copied_up_id)
            except Exception as e:
                logger.warning("Failed to send global UP file (%s): %s", up_mid, e)

    sent_count = 0
    missing_fwd_ids: Set[int] = set()
    for mid in ordered_ids:
        try:
            copied_mid = await _native_bot_api_copy_message(
                forward_client,
                chat_id=target_user_id,
                from_chat_id=source_ch_id,
                message_id=mid,
                protect_content=effective_restrict,
            )
            if copied_mid:
                sent_bot_msg_ids.append(copied_mid)
                sent_count += 1
            else:
                missing_fwd_ids.add(mid)
                continue
        except RPCError as e:
            err_str = str(e)
            if "MESSAGE_ID_INVALID" in err_str or "MESSAGE_IDS_EMPTY" in err_str or "400" in err_str:
                logger.debug("Skipping & auto-cleaning missing/invalid channel msg_id=%s: %s", mid, e)
                missing_fwd_ids.add(mid)
            else:
                logger.warning("Skipping msg_id=%s due to RPCError: %s", mid, e)
            continue

    # Auto-deletion of missing/invalid message IDs disabled so disconnected channels never wipe saved IDs

    # Global file DOWN (direct copy, NOT forward)
    if send_global_files and LOG_CHANNEL_ID is not None:
        down_mid = ap_get_global_file_id("down")
        if down_mid:
            try:
                copied_down_id = await _native_bot_api_copy_message(
                    forward_client,
                    chat_id=target_user_id,
                    from_chat_id=LOG_CHANNEL_ID,
                    message_id=down_mid,
                    protect_content=effective_restrict,
                )
                if copied_down_id:
                    sent_bot_msg_ids.append(copied_down_id)
            except Exception as e:
                logger.warning("Failed to send global DOWN file (%s): %s", down_mid, e)

    if show_id_open_msg:
        end_notice = await forward_client.send_message(
            target_user_id,
            f"<b>✅ {html.escape(display_name)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            f"<b>🎉 Completed! {sent_count}/{len(ordered_ids)} messages forwarded.</b>",
            protect_content=effective_restrict,
        )
        if end_notice and getattr(end_notice, "id", None):
            sent_bot_msg_ids.append(end_notice.id)

    if effective_auto_delete > 0 and sent_bot_msg_ids:
        asyncio.create_task(
            _delete_messages_after_delay(
                forward_client, target_user_id, sent_bot_msg_ids, float(effective_auto_delete)
            )
        )
    return True


async def forward_channel_messages_by_id(
    forward_client: Client,
    target_user_id: int,
    fallback_message: Optional[Message],
    unique_id: str,
    target_msg_ids: Optional[List[int]] = None,
    force_direct_all: bool = False,
    custom_label: Optional[str] = None,
) -> bool:
    if _is_url_target(unique_id):
        url_clean = _normalize_url(unique_id)
        await forward_client.send_message(
            target_user_id,
            f"<b>🔗 {html.escape(custom_label or 'Link')}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            "<b>Click below to open:</b>",
            reply_markup=InlineKeyboardMarkup(
                [[InlineKeyboardButton("🌐 Open Link", url=url_clean)]]
            ),
        )
        return True

    slot, rec, _ = find_record_across_stores(unique_id)
    if get_channel_id_for_slot(slot or 1) is None:
        await forward_client.send_message(
            target_user_id, "<b>❌ Channel ID is not set.</b>"
        )
        return False
    if not isinstance(rec, dict):
        await forward_client.send_message(
            target_user_id, "<b>❌ Expired or invalid ID.</b>"
        )
        return False

    base_name = str(rec.get("name") or unique_id)
    display_name = custom_label if custom_label else base_name
    all_ids = _clean_msg_ids_preserve_order(rec.get("message_ids") or [])

    if target_msg_ids is not None:
        return await _forward_specific_msg_ids(
            forward_client, target_user_id, display_name, target_msg_ids, unique_id=unique_id
        )

    if not all_ids:
        await forward_client.send_message(
            target_user_id,
            f"<b>✨ {html.escape(display_name)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            "<b>ℹ️ No channel messages saved under this ID.</b>",
        )
        return False

    return await _forward_specific_msg_ids(
        forward_client, target_user_id, display_name, all_ids, unique_id=unique_id
    )


async def handle_button_temp_link_prompt(
    bot1_client: Client,
    user_id: int,
    bot1_message: Message,
    unique_id: str,
    multi_user_ids: Optional[Dict[int, str]] = None,
    custom_msg_ids: Optional[List[int]] = None,
    custom_label: Optional[str] = None,
) -> None:
    entry = create_user_temp_link(
        owner_user_id=user_id,
        real_unique_id=unique_id,
        multi_user_ids=multi_user_ids,
        custom_msg_ids=custom_msg_ids,
        custom_label=custom_label,
    )
    target_client = sender_app if sender_app is not None else bot1_client
    bot2_uname = await ensure_bot_username(target_client)
    bot1_uname = await ensure_bot_username(bot1_client)
    deep_bot_name = bot2_uname or bot1_uname or "tahdanime_bot"
    deep_link = f"https://t.me/{deep_bot_name}?start={entry.temp_id}"

    label_line = f"<b>📌 {html.escape(custom_label)}</b>\n\n" if custom_label else ""
    msg_text = (
        f"{label_line}"
        "<b>🚀 Files have been sent to Bot 2. Click the button below to go directly there:</b>\n\n"
        "<b>⏳ This link will stop working after 1 minute and this message will be deleted.</b>\n"
        "<b>⚠️ You cannot create more than one link at a time; creating a new link deletes the previous link early.</b>"
    )
    kb = InlineKeyboardMarkup([[InlineKeyboardButton("🤖 Open Bot 2", url=deep_link)]])

    sent_msg = await bot1_message.reply_text(msg_text, reply_markup=kb)
    entry.prompt_chat_id = bot1_message.chat.id
    entry.prompt_message_id = sent_msg.id
    entry.cleanup_task = asyncio.create_task(
        _expire_temp_link_after_delay(entry.temp_id, delay=TEMP_ID_TTL_SECONDS)
    )


async def show_bot1_id_options_or_direct_link(
    bot1_client: Client,
    user_id: int,
    bot1_message: Message,
    linked_value: str,
    back_callback: str,
    full_title: Optional[str] = None,
) -> None:
    if _is_url_target(linked_value):
        url_clean = _normalize_url(linked_value)
        title_disp = full_title or url_clean
        rows: List[List[InlineKeyboardButton]] = [
            [InlineKeyboardButton("🌐 Open Link", url=url_clean)]
        ]
        if back_callback != "none":
            rows.append([InlineKeyboardButton("🔙 Back", callback_data=back_callback)])
        await safe_edit_message(
            bot1_message,
            f"<b>🔗 {html.escape(title_disp)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            "<b>Click below to open the link:</b>",
            InlineKeyboardMarkup(rows),
        )
        return

    _, rec, _ = find_record_across_stores(linked_value)
    if not isinstance(rec, dict):
        rows = (
            [[InlineKeyboardButton("🔙 Back", callback_data=back_callback)]]
            if back_callback != "none"
            else []
        )
        await safe_edit_message(
            bot1_message,
            f"<b>📌 {html.escape(full_title or linked_value)}</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            "<b>❌ Expired or invalid ID.</b>",
            InlineKeyboardMarkup(rows),
        )
        return

    rec_name = str(rec.get("name") or linked_value)
    display_title = full_title or rec_name
    all_ids = _clean_msg_ids_preserve_order(rec.get("message_ids") or [])

    if not all_ids:
        await handle_button_temp_link_prompt(
            bot1_client,
            user_id,
            bot1_message,
            linked_value,
            custom_label=display_title,
        )
        return

    info = await analyze_channel_messages_for_id(bot1_client, linked_value)
    qualities: Dict[str, List[int]] = info.get("qualities", {})
    episodes: Dict[str, List[int]] = info.get("episodes", {})

    if not qualities and not episodes:
        await handle_button_temp_link_prompt(
            bot1_client,
            user_id,
            bot1_message,
            linked_value,
            custom_msg_ids=all_ids,
            custom_label=display_title,
        )
        return

    s_key = _new_menu_session_key()
    BOT1_ID_MENU_SESSIONS[(user_id, s_key)] = {
        "unique_id": linked_value,
        "name": display_title,
        "all_ids": all_ids,
        "qualities": qualities,
        "episodes": episodes,
        "back_cb": back_callback,
    }

    opt_lines: List[str] = ["1. All Video Send"]
    rows = [
        [InlineKeyboardButton("📦 All Video Send", callback_data=f"b1opt|all|{s_key}")]
    ]
    next_num = 2
    if episodes:
        opt_lines.append(f"{next_num}. Episode List")
        rows.append(
            [InlineKeyboardButton("📺 Episode List", callback_data=f"b1opt|ep|{s_key}")]
        )
        next_num += 1
    if qualities:
        opt_lines.append(f"{next_num}. Quality")
        rows.append(
            [InlineKeyboardButton("🎬 Quality", callback_data=f"b1opt|q|{s_key}")]
        )
    if back_callback != "none":
        rows.append([InlineKeyboardButton("🔙 Back", callback_data=back_callback)])

    body_text = format_numbered_items_message(
        header_title=f"✨ {display_title}",
        subtitle="Select an option below:",
        numbered_lines=opt_lines,
    )
    await safe_edit_message(bot1_message, body_text, InlineKeyboardMarkup(rows))


# ============================================================
# Filter Renderers (Bold Numbered Text + <----------> + Inline Buttons + Dynamic Jump)
# ============================================================
def _path_to_str(path: List[int]) -> str:
    return ",".join(str(x) for x in path)


def _str_to_path(s: str) -> List[int]:
    if not s:
        return []
    return [int(x) for x in s.split(",") if x.isdigit()]


def _button_list_back_cb(
    cat_key: str,
    page: int,
    path: List[int],
    mode: str = "view",
    jump: int = 1,
    root_path_s: str = "",
    search_root_path: Optional[List[int]] = None,
    search_root_page: int = 0,
    nav_pages: Optional[Dict[str, int]] = None,
) -> str:
    np_map = nav_pages if isinstance(nav_pages, dict) else {}
    if cat_key == "single":
        p_str = _path_to_str(path)
        return f"fiso|{p_str}|{jump}"
    if root_path_s == "search" or cat_key == "search":
        if search_root_path and path == search_root_path:
            return f"fsrpage|{mode}|{search_root_page}|{jump}"
        if cat_key == "search" and not search_root_path:
            return f"fsrpage|{mode}|{page}|{jump}"
        if len(path) <= 1:
            return f"fsrpage|{mode}|{search_root_page}|{jump}"
        parent_s = _path_to_str(path[:-1])
        p_page = np_map.get(parent_s, 0)
        return f"fsub|{mode}|none|{parent_s}|{p_page}|{jump}|search"
    root_path = _str_to_path(root_path_s)
    if root_path:
        if path == root_path or len(path) <= len(root_path):
            r_str = _path_to_str(root_path)
            return f"fiso|{r_str}|{jump}"
        parent_s = _path_to_str(path[:-1])
        p_page = np_map.get(parent_s, 0)
        ck = cat_key if cat_key else "none"
        return f"fsub|{mode}|{ck}|{parent_s}|{p_page}|{jump}|{root_path_s}"
    if len(path) <= 1 and not root_path:
        r_page = np_map.get("root", page)
        return (
            f"fpage|none|{r_page}|{jump}"
            if mode == "view"
            else f"fepage|none|{r_page}|{jump}"
        )
    parent_s = _path_to_str(path[:-1])
    p_page = np_map.get(parent_s, page)
    ck = cat_key if cat_key else "none"
    r_part = root_path_s if root_path_s else "root"
    return f"fsub|{mode}|{ck}|{parent_s}|{p_page}|{jump}|{r_part}"


def render_single_isolated_button_view(
    path: List[int], jump: int = 1
) -> Tuple[str, InlineKeyboardMarkup]:
    f_data = read_filter_data()
    buttons = f_data.get("b", [])
    node = get_node_by_path(buttons, path)
    if not node:
        return "<b>❌ Button not found.</b>", InlineKeyboardMarkup([])

    clean_t = display_clean_title(node["title"])
    suffix = " ▶" if node.get("subs") else ""
    p_str = _path_to_str(path)
    label_txt = f"1. {clean_t}{suffix}"
    text = f"<b>{html.escape(label_txt)}</b>"
    kb = InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton(
                    label_txt,
                    callback_data=f"fbtn|single|0|{p_str}|{jump}|{p_str}",
                )
            ]
        ]
    )
    return text, kb


def render_filter_buttons_page(
    page: int, mode: str = "view", jump: int = 1
) -> Tuple[Optional[str], Optional[InlineKeyboardMarkup]]:
    f_data = read_filter_data()
    buttons = f_data.get("b", [])
    total = len(buttons)
    if total == 0:
        return None, None

    max_page = max(0, (total - 1) // FILTER_PER_PAGE)
    total_pages = max_page + 1
    page = max(0, min(page, max_page))
    active_jump = normalize_jump_for_pages(jump, total_pages)

    start = page * FILTER_PER_PAGE
    end = min(start + FILTER_PER_PAGE, total)

    page_cb_prefix = "fpage" if mode == "view" else "fepage"
    mode_tag = "Edit Filter" if mode == "edit" else "Filter Buttons"

    numbered_lines: List[str] = []
    kb_rows: List[List[InlineKeyboardButton]] = []

    for idx in range(start, end):
        btn = buttons[idx]
        clean_t = display_clean_title(btn["title"])
        suffix = " ▶" if btn.get("subs") else ""
        numbered_lines.append(f"{idx + 1}. {clean_t}{suffix}")

        btn_label = f"{idx + 1}. {clean_t}{suffix}"
        cb_data = (
            f"fbtn|none|{page}|{idx}|{active_jump}|root"
            if mode == "view"
            else f"febtn|none|{page}|{idx}|{active_jump}|root"
        )
        kb_rows.append([InlineKeyboardButton(btn_label, callback_data=cb_data)])

    text = format_numbered_items_message(
        header_title=f"📂 {mode_tag}",
        subtitle=f"Page {page + 1}/{total_pages} | Total: {total}",
        numbered_lines=numbered_lines,
    )

    next_page = compute_next_page_with_jump(page, max_page, active_jump, +1)
    prev_page = compute_next_page_with_jump(page, max_page, active_jump, -1)

    nav_rows = build_pagination_rows(
        page=page,
        max_page=max_page,
        jump=active_jump,
        prev_cb=f"{page_cb_prefix}|none|{prev_page}|{active_jump}",
        next_cb=f"{page_cb_prefix}|none|{next_page}|{active_jump}",
        jump_cb_builder=lambda s: f"{page_cb_prefix}|none|{page}|{s}",
    )
    kb_rows.extend(nav_rows)
    if mode == "edit":
        kb_rows.insert(
            0, [InlineKeyboardButton("🔍 Search Button to Edit", callback_data="fe_search_open")]
        )
    return text, InlineKeyboardMarkup(kb_rows)


def render_node_list_page(
    path: List[int],
    page: int,
    mode: str = "view",
    category_key: Optional[str] = None,
    jump: int = 1,
    root_path_s: str = "",
    search_root_path: Optional[List[int]] = None,
    search_root_page: int = 0,
    nav_pages: Optional[Dict[str, int]] = None,
) -> Tuple[str, InlineKeyboardMarkup]:
    f_data = read_filter_data()
    buttons = f_data.get("b", [])

    if not path:
        txt, kb = render_filter_buttons_page(page=page, mode=mode, jump=jump)
        if txt and kb:
            return txt, kb
        return "<b>📂 No filter buttons found.</b>", InlineKeyboardMarkup([])

    parent_node = get_node_by_path(buttons, path)
    subs = parent_node.get("subs", []) if parent_node else []
    parent_title_raw = parent_node["title"] if parent_node else "Sub-Buttons"
    parent_title_clean = display_clean_title(parent_title_raw)
    use_l_categories = has_code_l(parent_title_raw)

    root_path = _str_to_path(root_path_s)
    r_part = root_path_s if root_path_s else "root"

    np_map = nav_pages if isinstance(nav_pages, dict) else {}
    show_back_btn = True
    back_cb = ""
    if r_part == "search" or category_key == "search":
        if search_root_path and path == search_root_path:
            back_cb = f"fsrpage|{mode}|{search_root_page}|{jump}"
        elif category_key == "search" and not search_root_path:
            back_cb = f"fsrpage|{mode}|{search_root_page}|{jump}"
        elif len(path) == 1:
            back_cb = f"fsrpage|{mode}|{search_root_page}|{jump}"
        else:
            parent_path_str = _path_to_str(path[:-1])
            p_page = np_map.get(parent_path_str, 0)
            back_cb = f"fsub|{mode}|none|{parent_path_str}|{p_page}|{jump}|search"
    elif root_path and path == root_path:
        # First sub-button opened from isolated filter ID link -> go back to isolated button view
        back_cb = f"fiso|{_path_to_str(root_path)}|{jump}"
    elif root_path and len(path) > len(root_path):
        parent_path_str = _path_to_str(path[:-1])
        p_page = np_map.get(parent_path_str, 0)
        back_cb = f"fsub|{mode}|none|{parent_path_str}|{p_page}|{jump}|{r_part}"
    elif len(path) == 1:
        r_page = np_map.get("root", 0)
        back_cb = f"fpage|none|{r_page}|{jump}" if mode == "view" else f"fepage|none|{r_page}|{jump}"
    else:
        parent_path_str = _path_to_str(path[:-1])
        p_page = np_map.get(parent_path_str, 0)
        back_cb = f"fsub|{mode}|none|{parent_path_str}|{p_page}|{jump}|{r_part}"

    path_s = _path_to_str(path)
    all_sub_entries: List[Tuple[List[int], dict]] = [
        (path + [i], s) for i, s in enumerate(subs)
    ]

    if use_l_categories and (not category_key or category_key in ("none", "search")):
        buckets = get_categorized_nodes(all_sub_entries)
        active_cats = get_ordered_active_categories(buckets)
        cat_lines: List[str] = []
        rows: List[List[InlineKeyboardButton]] = []
        letter_row: List[InlineKeyboardButton] = []

        for idx_c, ck in enumerate(active_cats, start=1):
            disp_c = get_category_display_name(ck)
            cat_lines.append(f"{idx_c}. {disp_c} ({len(buckets[ck])})")
            c_btn = InlineKeyboardButton(
                f"{idx_c}. {disp_c}",
                callback_data=f"fsub|{mode}|{ck}|{path_s}|0|{jump}|{r_part}",
            )
            if ck.startswith("letter_"):
                letter_row.append(c_btn)
                if len(letter_row) == 3:
                    rows.append(letter_row)
                    letter_row = []
            else:
                rows.append([c_btn])
        if letter_row:
            rows.append(letter_row)
        if show_back_btn and back_cb:
            rows.append([InlineKeyboardButton("🔙 Back", callback_data=back_cb)])

        mode_tag = "Edit" if mode == "edit" else "Categories"
        text = format_numbered_items_message(
            header_title=f"📁 {parent_title_clean} ({mode_tag})",
            subtitle=f"Total Sub-Buttons: {len(all_sub_entries)}",
            numbered_lines=cat_lines,
        )
        return text, InlineKeyboardMarkup(rows)

    if use_l_categories and category_key and category_key != "none":
        buckets = get_categorized_nodes(all_sub_entries)
        items = buckets.get(category_key, [])
        cat_label = get_category_display_name(category_key)
        header_title = f"{parent_title_clean} — {cat_label}"
        back_to_cats_cb = f"fsub|{mode}|none|{path_s}|0|{jump}|{r_part}"
    else:
        items = all_sub_entries
        header_title = parent_title_clean
        back_to_cats_cb = back_cb

    total = len(items)
    max_page = max(0, (total - 1) // FILTER_PER_PAGE) if total else 0
    total_pages = max_page + 1
    page = max(0, min(page, max_page))
    active_jump = normalize_jump_for_pages(jump, total_pages)

    start = page * FILTER_PER_PAGE
    end = min(start + FILTER_PER_PAGE, total)

    mode_tag = "Edit" if mode == "edit" else "Buttons"
    numbered_lines: List[str] = []
    kb_rows: List[List[InlineKeyboardButton]] = []

    for i in range(start, end):
        item_path, btn = items[i]
        clean_t = display_clean_title(btn["title"])
        suffix = " ▶" if btn.get("subs") else ""
        numbered_lines.append(f"{i + 1}. {clean_t}{suffix}")

        p_str = _path_to_str(item_path)
        cb_data = (
            f"fbtn|{category_key or 'none'}|{page}|{p_str}|{active_jump}|{r_part}"
            if mode == "view"
            else f"febtn|{category_key or 'none'}|{page}|{p_str}|{active_jump}|{r_part}"
        )
        kb_rows.append(
            [InlineKeyboardButton(f"{i + 1}. {clean_t}{suffix}", callback_data=cb_data)]
        )

    text = format_numbered_items_message(
        header_title=f"📁 {header_title} ({mode_tag})",
        subtitle=f"Page {page + 1}/{total_pages} | Total: {total}",
        numbered_lines=numbered_lines,
    )

    page_cb_prefix = f"fsub|{mode}|{category_key or 'none'}|{path_s}"
    next_page = compute_next_page_with_jump(page, max_page, active_jump, +1)
    prev_page = compute_next_page_with_jump(page, max_page, active_jump, -1)

    nav_rows = build_pagination_rows(
        page=page,
        max_page=max_page,
        jump=active_jump,
        prev_cb=f"{page_cb_prefix}|{prev_page}|{active_jump}|{r_part}",
        next_cb=f"{page_cb_prefix}|{next_page}|{active_jump}|{r_part}",
        jump_cb_builder=lambda s: f"{page_cb_prefix}|{page}|{s}|{r_part}",
    )
    kb_rows.extend(nav_rows)
    if show_back_btn and back_to_cats_cb:
        kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data=back_to_cats_cb)])
    return text, InlineKeyboardMarkup(kb_rows)


def render_search_results_page(
    query: str, page: int, mode: str = "view", jump: int = 1
) -> Tuple[str, InlineKeyboardMarkup]:
    f_data = read_filter_data()
    buttons = f_data.get("b", [])
    matches = search_all_buttons(buttons, query)
    total = len(matches)
    max_page = max(0, (total - 1) // FILTER_PER_PAGE) if total else 0
    total_pages = max_page + 1
    page = max(0, min(page, max_page))
    active_jump = normalize_jump_for_pages(jump, total_pages)

    start = page * FILTER_PER_PAGE
    end = min(start + FILTER_PER_PAGE, total)

    numbered_lines: List[str] = []
    kb_rows: List[List[InlineKeyboardButton]] = []

    for i in range(start, end):
        p_list, btn = matches[i]
        clean_t = display_clean_title(btn["title"])
        suffix = " ▶" if btn.get("subs") else ""
        numbered_lines.append(f"{i + 1}. {clean_t}{suffix}")

        p_str = _path_to_str(p_list)
        cb_data = (
            f"fbtn|search|{page}|{p_str}|{active_jump}|search"
            if mode == "view"
            else f"febtn|search|{page}|{p_str}|{active_jump}|search"
        )
        kb_rows.append(
            [InlineKeyboardButton(f"{i + 1}. {clean_t}{suffix}", callback_data=cb_data)]
        )

    text = format_numbered_items_message(
        header_title=f"🔍 Search: {query}",
        subtitle=f"Page {page + 1}/{total_pages} | Results: {total}",
        numbered_lines=numbered_lines,
    )

    next_page = compute_next_page_with_jump(page, max_page, active_jump, +1)
    prev_page = compute_next_page_with_jump(page, max_page, active_jump, -1)

    nav_rows = build_pagination_rows(
        page=page,
        max_page=max_page,
        jump=active_jump,
        prev_cb=f"fsrpage|{mode}|{prev_page}|{active_jump}",
        next_cb=f"fsrpage|{mode}|{next_page}|{active_jump}",
        jump_cb_builder=lambda s: f"fsrpage|{mode}|{page}|{s}",
    )
    kb_rows.extend(nav_rows)
    return text, InlineKeyboardMarkup(kb_rows)


def render_filter_node_edit_menu(
    node: dict,
    path_s: str,
    cat_key: str = "none",
    page_s: int = 0,
    jump_s: int = 1,
    root_path_s: str = "root",
) -> Tuple[str, InlineKeyboardMarkup]:
    subs = node.get("subs") if isinstance(node.get("subs"), list) else []
    has_subs = bool(subs)
    node_uid = str(node.get("uid") or "").strip()

    linked_disp = (
        "<i>None (Has sub-buttons)</i>"
        if has_subs
        else (
            f"<code>{html.escape(node['id'])}</code>"
            if node.get("id")
            else "<i>None</i>"
        )
    )
    uid_disp = f"<code>{html.escape(node_uid)}</code>" if node_uid else "<i>None</i>"

    if len(path_s.split(",")) <= 1:
        list_back_cb = (
            f"fepage|none|{page_s}|{jump_s}"
            if cat_key != "search"
            else f"fsrpage|edit|{page_s}|{jump_s}"
        )
    else:
        parent_s = ",".join(path_s.split(",")[:-1])
        list_back_cb = f"febtn|{cat_key}|0|{parent_s}|{jump_s}|{root_path_s}"

    row1: List[InlineKeyboardButton] = [
        InlineKeyboardButton("✏️ Title Edit", callback_data=f"fe_title|{path_s}")
    ]
    if not has_subs:
        row1.append(
            InlineKeyboardButton("🔗 ID/Link Edit", callback_data=f"fe_id|{path_s}")
        )

    row2 = [
        InlineKeyboardButton("➕ Add Sub-Button", callback_data=f"fe_addsub|{path_s}"),
        InlineKeyboardButton(
            "🗑 Delete",
            callback_data=f"fe_del_ask|{cat_key}|{page_s}|{path_s}|{jump_s}",
        ),
    ]

    kb_rows: List[List[InlineKeyboardButton]] = [row1, row2]

    if node_uid:
        kb_rows.append(
            [
                InlineKeyboardButton("🔗 ID Link", callback_data=f"fe_getlink|{path_s}"),
                InlineKeyboardButton(
                    "🔄 Change ID", callback_data=f"fe_chg_uid|{path_s}"
                ),
            ]
        )

    kb_rows.append([InlineKeyboardButton("📋 Code", callback_data=f"fe_code|{path_s}")])

    sub_slice, sub_start, sub_page, _, sub_total_pages, sub_jump, sub_nav_rows = (
        paginate_items_with_jump(
            subs,
            page=page_s,
            jump=jump_s,
            per_page=FILTER_PER_PAGE,
            prev_cb_builder=lambda pv, j: f"febtn|{cat_key}|{pv}|{path_s}|{j}|{root_path_s}",
            next_cb_builder=lambda nx, j: f"febtn|{cat_key}|{nx}|{path_s}|{j}|{root_path_s}",
            jump_cb_builder=lambda pg, s: f"febtn|{cat_key}|{pg}|{path_s}|{s}|{root_path_s}",
        )
    )
    for offset, sub_node in enumerate(sub_slice):
        s_idx = sub_start + offset
        sub_path_s = f"{path_s},{s_idx}" if path_s else str(s_idx)
        sub_title_clean = display_clean_title(sub_node["title"])
        sub_label = (
            f"{s_idx + 1}. ↳ {sub_title_clean} ▶"
            if sub_node.get("subs")
            else f"{s_idx + 1}. ↳ {sub_title_clean}"
        )
        kb_rows.append(
            [
                InlineKeyboardButton(
                    sub_label,
                    callback_data=f"febtn|{cat_key}|0|{sub_path_s}|{sub_jump}|{root_path_s}",
                )
            ]
        )
    kb_rows.extend(sub_nav_rows)

    kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data=list_back_cb)])

    sub_page_info = f" (Page {sub_page + 1}/{sub_total_pages})" if sub_total_pages > 1 else ""
    text = (
        f"<b>🛠 Filter Button Edit</b>\n\n"
        f"<b>• Title: {html.escape(node['title'])}</b>\n"
        f"<b>• Filter UID: {uid_disp}</b>\n"
        f"<b>• Linked ID/Link: {linked_disp}</b>\n"
        f"<b>• Sub-buttons: {len(subs)}{sub_page_info}</b>"
    )
    return text, InlineKeyboardMarkup(kb_rows)


# ============================================================
# Edit ID Page Renderer (Normal Serial 1, 2, 3... + Updated Buttons)
# ============================================================
def render_edit_page(
    unique_id: str, page: int, jump: int = 1
) -> Tuple[str, InlineKeyboardMarkup]:
    slot, rec, _ = find_record_across_stores(unique_id)
    entry = _normalize_entry(unique_id, rec)
    name = entry["name"]
    msg_ids = _clean_msg_ids_preserve_order(entry["message_ids"])
    total = len(msg_ids)

    max_page = max(0, (total - 1) // EDIT_PER_PAGE) if total else 0
    total_pages = max_page + 1
    page = max(0, min(page, max_page))
    active_jump = normalize_jump_for_pages(jump, total_pages)

    start = page * EDIT_PER_PAGE
    end = min(start + EDIT_PER_PAGE, total)

    lines: List[str] = [
        f"<b>🛠 ID: {html.escape(unique_id)}</b>",
        f"<b>🏷 Name: {html.escape(name)}</b>",
        f"<b>📨 Total Channel Messages: {total}</b>",
        f"<b>📄 Page {page + 1}/{total_pages}</b>",
        "",
    ]

    if total == 0:
        lines.append("<b>No channel message IDs saved.</b>")
    else:
        for i in range(start, end):
            serial = i + 1
            lines.append(f"<b>{serial} → Msg ID: {msg_ids[i]}</b>")

    next_page = compute_next_page_with_jump(page, max_page, active_jump, +1)
    prev_page = compute_next_page_with_jump(page, max_page, active_jump, -1)

    kb_rows = build_pagination_rows(
        page=page,
        max_page=max_page,
        jump=active_jump,
        prev_cb=f"e_page|{unique_id}|{prev_page}|{active_jump}",
        next_cb=f"e_page|{unique_id}|{next_page}|{active_jump}",
        jump_cb_builder=lambda s: f"e_jump|{unique_id}|{page}|{s}",
    )

    row1 = [
        InlineKeyboardButton("✏️ Edit Name", callback_data=f"e_rename|{unique_id}"),
        InlineKeyboardButton("📌 Set Active", callback_data=f"e_setactive|{unique_id}"),
    ]
    row2 = [
        InlineKeyboardButton("➕ Add Msg IDs", callback_data=f"e_addmids|{unique_id}"),
        InlineKeyboardButton("🔢 Set Msg ID", callback_data=f"e_setorder|{unique_id}"),
    ]
    row3 = [
        InlineKeyboardButton(
            "🗑 Remove Serials", callback_data=f"e_delserials|{unique_id}"
        ),
        InlineKeyboardButton("🗑 Clear All Msg", callback_data=f"e_clearmids|{unique_id}"),
    ]
    row4 = [
        InlineKeyboardButton("🗑 Delete ID", callback_data=f"e_delrec_ask|{unique_id}"),
    ]

    kb_rows.extend([row1, row2, row3, row4])
    return "\n".join(lines), InlineKeyboardMarkup(kb_rows)


# ============================================================
# Bot 1 Handlers
# ============================================================
@app.on_message(filters.command(["start", "help"]) & filters.private)
async def start_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not user_id:
        return

    if ap_is_banned(user_id):
        await message.reply_text("<b>🚫 You are banned from using this bot.</b>")
        return

    register_bot_user(user_id)

    parts_early = (message.text or "").strip().split(maxsplit=1)
    early_payload = clean_text_input(parts_early[1]) if len(parts_early) == 2 and parts_early[1].strip() else None
    unjoined = await get_unjoined_force_sub_channels(client, user_id)
    if unjoined:
        await send_force_sub_prompt(
            client,
            message.chat.id,
            unjoined,
            payload=early_payload,
            user_id=user_id,
        )
        return

    allowed = is_authorized(user_id)
    await ensure_bot_username(client)

    st = get_state(user_id)
    reset_all_command_modes(st)
    st["filter_jump"] = 1

    parts = (message.text or "").strip().split(maxsplit=1)
    if len(parts) == 2 and parts[1].strip():
        target = clean_text_input(parts[1])
        f_data = read_filter_data()
        buttons = f_data.get("b", [])

        matched_path = find_node_path_by_filter_uid(buttons, target)
        if matched_path is not None:
            matched_node = get_node_by_path(buttons, matched_path)
            btn_title = (
                display_clean_title(matched_node["title"]) if matched_node else target
            )
            await send_non_allowed_user_log(
                client,
                message.from_user,
                "Filter ID Link Opened",
                f"Button: {btn_title} | UID: {target}",
            )
            iso_text, iso_kb = render_single_isolated_button_view(matched_path, jump=1)
            await message.reply_text(iso_text, reply_markup=iso_kb)
            return

        if not allowed:
            await send_non_allowed_user_log(
                client,
                message.from_user,
                "Deep Link / Search",
                f"Payload: {target}",
            )

        if buttons:
            st["last_search_query"] = target
            res_text, res_kb = render_search_results_page(
                target, page=0, mode="view", jump=1
            )
            sent_sr = await message.reply_text(res_text, reply_markup=res_kb)
            _save_search_msg_ctx(sent_sr, target)
        else:
            await message.reply_text(
                f"<b>❌ No search results found for: {html.escape(target)}</b>"
            )
        return

    if not allowed:
        await send_non_allowed_user_log(
            client, message.from_user, "/start", "Opened Bot 1 start"
        )
        await send_admin_start_message_if_needed(client, message.chat.id, is_allowed=False)
        hide_fl_u, _ = ap_get_filter_list_settings()
        if not hide_fl_u:
            list_text, list_kb = render_filter_buttons_page(page=0, mode="view", jump=1)
            if list_text and list_kb:
                await message.reply_text(list_text, reply_markup=list_kb)
            else:
                await message.reply_text("<b>🔎 Send any text to search filter buttons.</b>")
        return

    is_adm, adm_msg = await check_channel_is_admin(client)
    if not is_adm:
        await message.reply_text(adm_msg)

    await send_admin_start_message_if_needed(client, message.chat.id, is_allowed=True)
    await message.reply_text(build_command_list_text())

    hide_fl_a, _ = ap_get_filter_list_settings()
    if not hide_fl_a:
        list_text, list_kb = render_filter_buttons_page(page=0, mode="view", jump=1)
        if list_text and list_kb:
            await message.reply_text(list_text, reply_markup=list_kb)
        else:
            await message.reply_text(
                "<b>🤖 Bot 1 Ready (Search &amp; Filter)!</b>\n\n"
                "<b>Send any text to search (Bot 1 does not forward messages).</b>"
            )


@app.on_message(filters.command(["commands"]) & filters.private)
async def commands_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return
    await message.reply_text(build_command_list_text())


def build_create_id_channel_kb() -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup(
        [
            [
                InlineKeyboardButton("📺 Channel 01", callback_data="cid_pick|1"),
                InlineKeyboardButton("📺 Channel 02", callback_data="cid_pick|2"),
            ]
        ]
    )


@app.on_message(filters.command(["create_id", "createid"]) & filters.private)
async def create_id_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return

    st = get_state(user_id)
    if st.get("creating_id_mode"):
        reset_all_command_modes(st)
        await message.reply_text("<b>🆕 Create ID Mode disabled.</b>")
        return

    reset_all_command_modes(st)
    st["creating_id_mode"] = True
    await message.reply_text(
        "<b>🆕 Create ID Mode enabled!</b>\n"
        "<b>Select a channel below to create a new ID (send /create_id again to turn off):</b>",
        reply_markup=build_create_id_channel_kb(),
    )


@app.on_message(filters.command("edit_id") & filters.private)
async def edit_id_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return
    st = get_state(user_id)
    reset_all_command_modes(st)
    st["edit_step"] = "awaiting_edit_id"
    st["edit_id"] = None
    st["edit_page"] = 0
    st["edit_jump"] = 1
    await message.reply_text(
        "<b>🛠 Send the Unique ID you want to edit</b>\n"
        "<b>(or forward the channel pin message, e.g. <code>King 01 [aaa0]</code>):</b>"
    )


@app.on_message(filters.command("delete") & filters.private)
async def delete_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return
    st = get_state(user_id)
    if st.get("delete_mode"):
        st["delete_mode"] = False
        await message.reply_text("<b>🗑 Delete Mode disabled.</b>")
    else:
        reset_all_command_modes(st)
        st["delete_mode"] = True
        await message.reply_text(
            "<b>🗑 Delete Mode enabled!</b>\n<b>Send a Unique ID to delete it. Send /delete again to turn off.</b>"
        )


@app.on_message(filters.command("filter") & filters.private)
async def filter_mode_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return
    st = get_state(user_id)
    if st.get("filter_mode"):
        reset_all_command_modes(st)
        await message.reply_text("<b>🔎 Filter Mode disabled.</b>")
        return

    reset_all_command_modes(st)
    st["filter_mode"] = True
    read_filter_data()
    await message.reply_text(
        "<b>🔎 Filter Mode enabled! (Send /filter or another command to exit)</b>\n\n"
        "<b>• Buttons: button 01 / button 02 / button 03</b>\n"
        "<b>• With ID or Link: button 01 = [id_or_link]</b>\n"
        "<b>• Direct send: button 01 = [id_or_link]=</b>\n"
        "<b>• Categorized sub-buttons: button 01 [l] &gt; sub 1 = id / sub 2 = id</b>\n"
        "<b>• Codes: [s], [l], [i], [i,l,s], [i,s,l], [s,i]</b>\n"
        "<b>• Search: search name</b>",
        reply_markup=InlineKeyboardMarkup(
            [
                [
                    InlineKeyboardButton("✏️ Edit Filter", callback_data="fe_open_menu"),
                    InlineKeyboardButton("🔍 Search", callback_data="fe_search_open"),
                ]
            ]
        ),
    )


@app.on_message(filters.command("admin_power") & filters.private)
async def admin_power_handler(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not is_authorized(user_id):
        return
    if ap_is_banned(user_id):
        await message.reply_text("<b>🚫 You are banned from using this bot.</b>")
        return
    unjoined = await get_unjoined_force_sub_channels(client, user_id)
    if unjoined:
        await send_force_sub_prompt(client, message.chat.id, unjoined)
        return
    st = get_state(user_id)
    if st.get("admin_power_mode"):
        reset_all_command_modes(st)
        await message.reply_text("<b>⚡ Admin Power Mode disabled.</b>")
        return
    reset_all_command_modes(st)
    st["admin_power_mode"] = True
    read_admin_power_data()
    txt, kb = build_admin_power_main_menu()
    await message.reply_text(txt, reply_markup=kb)


@app.on_message(filters.service & filters.channel)
async def channel_service_handler(client: Client, message: Message) -> None:
    if CHANNEL_ID is None or message.chat.id != CHANNEL_ID:
        return
    if message.service == MessageServiceType.PINNED_MESSAGE:
        RECENT_PIN_SERVICE_IDS.add(message.id)
        await _cleanup_previous_pin_service_messages(
            client, CHANNEL_ID, current_msg_id=message.id
        )
    asyncio.create_task(_delete_after_delay(client, CHANNEL_ID, message.id, 1.0))


@app.on_message(filters.service & ~filters.channel)
async def user_service_handler(client: Client, message: Message) -> None:
    if message.chat:
        asyncio.create_task(
            _delete_after_delay(client, message.chat.id, message.id, 1.0)
        )


@app.on_chat_member_updated(filters.group)
async def bot1_group_admin_watch(client: Client, cmu: ChatMemberUpdated) -> None:
    try:
        me_id = BOT_ME_ID
        if me_id is None:
            await ensure_bot_username(client)
            me_id = BOT_ME_ID
        new_cm = cmu.new_chat_member
        if not new_cm or not new_cm.user or new_cm.user.id != me_id:
            return
        if new_cm.status not in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.OWNER):
            return
        chat = cmu.chat
        if not chat:
            return
        _save_pyrogram_peers_to_mongo(client, "bot1_peers")
        gid = chat.id
        if ap_is_group_blocked(gid) or ap_is_group_connected(gid):
            return
        g_name = str(getattr(chat, "title", None) or gid)
        g_link = "Not Available"
        if getattr(chat, "username", None):
            g_link = f"https://t.me/{chat.username}"
        else:
            try:
                ch_full = await client.get_chat(gid)
                if getattr(ch_full, "invite_link", None):
                    g_link = str(ch_full.invite_link)
            except Exception:
                pass
        req_kb = InlineKeyboardMarkup(
            [
                [
                    InlineKeyboardButton("✅ Connect", callback_data=f"ap|grp_act|c|{gid}"),
                    InlineKeyboardButton("🗑 Delete", callback_data=f"ap|grp_act|d|{gid}"),
                    InlineKeyboardButton("🚫 Block", callback_data=f"ap|grp_act|b|{gid}"),
                ]
            ]
        )
        req_text = (
            "<b>🔔 Bot Added as Admin in a Group!</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            f"<b>• Group Name: {html.escape(g_name)}</b>\n"
            f"<b>• Group ID: <code>{gid}</code></b>\n"
            f"<b>• Group Link: {html.escape(g_link)}</b>\n\n"
            "<b>Do you want to allow this group to use the bot?</b>"
        )
        for a_uid in sorted(ALLOWED_USERS):
            try:
                await client.send_message(a_uid, req_text, reply_markup=req_kb)
            except Exception:
                pass
    except Exception as e:
        logger.debug("bot1_group_admin_watch error: %s", e)


@app.on_message(filters.group & ~filters.service)
async def bot1_group_search_handler(client: Client, message: Message) -> None:
    if not message.chat:
        return
    gid = message.chat.id
    if not ap_is_group_connected(gid):
        return
    raw_q = clean_text_input(message.text or message.caption or "")
    if not raw_q:
        return
    f_data = read_filter_data()
    buttons = f_data.get("b", [])
    if not buttons:
        return
    matches = search_all_buttons(buttons, raw_q)
    if not matches:
        # Silent when no match is found in group
        return
    user_id = message.from_user.id if message.from_user else 0
    if user_id:
        st_g = get_state(user_id)
        st_g["last_search_query"] = raw_q
    res_text, res_kb = render_search_results_page(raw_q, page=0, mode="view", jump=1)
    _, fl_btn_name = ap_get_filter_list_settings()
    kb_rows = list(res_kb.inline_keyboard) if res_kb and res_kb.inline_keyboard else []
    kb_rows.append(
        [InlineKeyboardButton(fl_btn_name, callback_data="ap_view_all_list")]
    )
    sent_grp = await message.reply_text(res_text, reply_markup=InlineKeyboardMarkup(kb_rows))
    _save_search_msg_ctx(sent_grp, raw_q)


@app.on_message(filters.channel & ~filters.service)
async def channel_post_handler(client: Client, message: Message) -> None:
    cid = message.chat.id
    if CHANNEL_ID is not None and cid == CHANNEL_ID:
        slot = 1
    elif CHANNEL_ID_2 is not None and cid == CHANNEL_ID_2:
        slot = 2
    else:
        return
    _save_pyrogram_peers_to_mongo(client, "bot1_peers")
    res = append_message_id_to_active(message.id, slot=slot)
    if res:
        uid, name, count = res
        logger.info(
            "Channel %02d msg_id=%s saved to ID=%s (%s), total=%s",
            slot,
            message.id,
            uid,
            name,
            count,
        )


@app.on_callback_query()
async def callback_handler(client: Client, cb: CallbackQuery) -> None:
    user_id = cb.from_user.id if cb.from_user else None
    if not user_id:
        await safe_answer(cb)
        return

    if ap_is_banned(user_id):
        await safe_answer(cb, "🚫 You are banned from using this bot.", alert=True)
        return

    allowed = is_authorized(user_id)
    data = cb.data or ""
    st = get_state(user_id)

    if data == "fsub_chk":
        unjoined = await get_unjoined_force_sub_channels(client, user_id)
        if unjoined:
            await safe_answer(cb, "⚠️ Please join all required channels first!", alert=True)
            if cb.message:
                await send_force_sub_prompt(
                    client, cb.message.chat.id, unjoined, is_edit=True, msg_obj=cb.message
                )
            return
        await safe_answer(cb, "✅ Joined! You can now use the bot.", alert=True)
        pending_payload = st.pop("pending_fsub_payload", None)
        if cb.message:
            if pending_payload:
                f_data = read_filter_data()
                buttons = f_data.get("b", [])
                matched_path = find_node_path_by_filter_uid(buttons, pending_payload)
                if matched_path is not None:
                    iso_text, iso_kb = render_single_isolated_button_view(matched_path, jump=1)
                    await safe_edit_message(cb.message, iso_text, iso_kb)
                    return
                if buttons:
                    st["last_search_query"] = pending_payload
                    res_text, res_kb = render_search_results_page(
                        pending_payload, page=0, mode="view", jump=1
                    )
                    await safe_edit_message(cb.message, res_text, res_kb)
                    return
                await safe_edit_message(
                    cb.message,
                    f"<b>❌ No search results found for: {html.escape(pending_payload)}</b>",
                )
                return

            sent_sm = await send_admin_start_message_if_needed(
                client, cb.message.chat.id, is_allowed=allowed
            )
            hide_fl_cb, _ = ap_get_filter_list_settings()
            if not hide_fl_cb:
                list_text, list_kb = render_filter_buttons_page(page=0, mode="view", jump=1)
                if list_text and list_kb:
                    await cb.message.reply_text(list_text, reply_markup=list_kb)
                elif not sent_sm:
                    await safe_edit_message(
                        cb.message, "<b>✅ Verified! Send /start or any text to search.</b>"
                    )
            elif not sent_sm:
                await safe_edit_message(
                    cb.message, "<b>✅ Verified! Click View All List to browse buttons.</b>"
                )
        return

    if data == "ap_view_all_list":
        await safe_answer(cb)
        if cb.message:
            list_text, list_kb = render_filter_buttons_page(page=0, mode="view", jump=1)
            if list_text and list_kb:
                await cb.message.reply_text(list_text, reply_markup=list_kb)
            else:
                await cb.message.reply_text("<b>ℹ️ No filter buttons found.</b>")
        return

    if data.startswith("sync_ap|") and allowed:
        global AP_SYNC_CONFLICT
        choice = data.split("|", 1)[1]
        if not AP_SYNC_CONFLICT:
            await safe_answer(cb, "ℹ️ No pending Admin Power conflict.", alert=True)
            return
        selected = AP_SYNC_CONFLICT.get("local" if choice == "local" else "mongo") or {}
        write_admin_power_data(selected)
        AP_SYNC_CONFLICT = None
        await safe_answer(cb, "✅ Synced successfully!")
        lbl_choice = "Local JSON" if choice == "local" else "MongoDB Atlas"
        await safe_edit_message(
            cb.message,
            f"<b>✅ Admin Power data synced using {lbl_choice}!</b>\n"
            "<b>Both Local JSON and MongoDB now have the same data.</b>",
        )
        return

    unjoined_cb = await get_unjoined_force_sub_channels(client, user_id)
    if unjoined_cb:
        await safe_answer(cb, "⚠️ Please join all required channels first!", alert=True)
        if cb.message:
            await send_force_sub_prompt(client, cb.message.chat.id, unjoined_cb)
        return

    admin_only_prefixes = (
        "cid_pick|",
        "ap|",
        "fe_open_menu",
        "fe_search_open",
        "fepage|",
        "febtn|",
        "fe_title|",
        "fe_id|",
        "fe_addsub|",
        "fe_getlink|",
        "fe_chg_uid|",
        "fe_code|",
        "fe_del_ask|",
        "fe_del_ok|",
        "e_page|",
        "e_jump|",
        "e_rename|",
        "e_rand_id|",
        "e_custom_id|",
        "e_setactive|",
        "e_addmids|",
        "e_setorder|",
        "e_delserials|",
        "e_clearmids|",
        "e_delrec_ask|",
        "e_delrec_cancel|",
        "e_delrec_ok|",
    )
    if not allowed and (
        data == "fe_open_menu" or data.startswith(admin_only_prefixes)
    ):
        await safe_answer(cb, "Not authorized", alert=True)
        return

    # ---------- /create_id Channel Picker ----------
    if data.startswith("cid_pick|"):
        slot_s = data.split("|", 1)[1]
        slot = 2 if slot_s == "2" else 1
        target_ch = get_channel_id_for_slot(slot)
        if target_ch is None:
            await safe_answer(
                cb,
                f"⚠️ Channel {slot:02d} ID is not configured!",
                alert=True,
            )
            return
        await safe_answer(cb)
        st["creating_id_mode"] = True
        st["creating_id_slot"] = slot
        st["creating_id"] = True
        if cb.message:
            rule_hint = (
                "ID starts with '2' (e.g. 2aaa)"
                if slot == 2
                else "ID starts with a letter (e.g. aaa1)"
            )
            await cb.message.reply_text(
                f"<b>📺 Channel {slot:02d} selected ({rule_hint})</b>\n"
                "<b>🏷 Send the ID Name for the new ID:</b>"
            )
        return

    # ---------- Admin Power Callbacks (Allowed Users Only) ----------
    if data.startswith("ap|"):
        parts = data.split("|")
        action = parts[1] if len(parts) > 1 else "main"

        if action == "main":
            await safe_answer(cb)
            st["ap_step"] = None
            st["ap_gf_pos"] = None
            st["ap_fs_pending"] = None
            txt, kb = build_admin_power_main_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "r_tog":
            await safe_answer(cb)
            ap = read_admin_power_data()
            cur = ap.get("r", True) is not False
            if cur:
                ap["r"] = False
            else:
                ap.pop("r", None)
            write_admin_power_data(ap)
            txt, kb = build_admin_power_main_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        # --- Start Message ---
        if action == "sm":
            await safe_answer(cb)
            st["ap_step"] = None
            txt, kb = build_ap_start_msg_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "sm_add":
            await safe_answer(cb)
            st["ap_step"] = "ap_sm_text"
            if cb.message:
                await cb.message.reply_text(
                    "<b>💬 Send the new Start Message text (it will be sent in bold):</b>"
                )
            return

        if action == "sm_view":
            await safe_answer(cb)
            s_txt, _, _ = ap_get_start_message_data()
            if not s_txt:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No Start Message saved.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|sm")]]
                    ),
                )
                return
            await safe_edit_message(
                cb.message,
                f"<b>💬 Saved Start Message:</b>\n<b>{SEP_LINE}</b>\n<b>{html.escape(s_txt)}</b>",
                InlineKeyboardMarkup(
                    [
                        [
                            InlineKeyboardButton(
                                "🗑 Delete Start Message", callback_data="ap|sm_del"
                            )
                        ],
                        [InlineKeyboardButton("🔙 Back", callback_data="ap|sm")],
                    ]
                ),
            )
            return

        if action == "sm_del":
            await safe_answer(cb, "Start Message deleted.")
            ap = read_admin_power_data()
            sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
            sm.pop("t", None)
            if sm:
                ap["sm"] = sm
            else:
                ap.pop("sm", None)
            write_admin_power_data(ap)
            txt, kb = build_ap_start_msg_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "sm_allow_tog":
            await safe_answer(cb)
            ap = read_admin_power_data()
            sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
            if sm.get("a") is True:
                sm.pop("a", None)
            else:
                sm["a"] = True
            if sm:
                ap["sm"] = sm
            else:
                ap.pop("sm", None)
            write_admin_power_data(ap)
            txt, kb = build_ap_start_msg_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "sm_badd":
            await safe_answer(cb)
            st["ap_step"] = "ap_sm_btn"
            if cb.message:
                await cb.message.reply_text(
                    "<b>➕ Send Start Message buttons:</b>\n"
                    "<b>• New row: <code>button 01 = https://t.me/a / button 02 = https://t.me/b</code></b>\n"
                    "<b>• Same row: <code>button 01 = https://t.me/a // button 02 = https://t.me/b</code></b>"
                )
            return

        if action == "sm_bview":
            await safe_answer(cb)
            _, _, btn_rows = ap_get_start_message_data()
            if not btn_rows:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No Start Message buttons saved.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|sm")]]
                    ),
                )
                return
            kb_rows: List[List[InlineKeyboardButton]] = []
            for r_idx, row in enumerate(btn_rows):
                for c_idx, btn in enumerate(row):
                    if isinstance(btn, list) and len(btn) == 2:
                        kb_rows.append(
                            [
                                InlineKeyboardButton(btn[0], url=btn[1]),
                                InlineKeyboardButton(
                                    "🗑 Delete",
                                    callback_data=f"ap|sm_bdel|{r_idx}|{c_idx}",
                                ),
                            ]
                        )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|sm")])
            await safe_edit_message(
                cb.message,
                "<b>👁 Saved Start Message Buttons:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        if action == "sm_bdel" and len(parts) >= 4:
            await safe_answer(cb, "Button deleted.")
            r_idx, c_idx = int(parts[2]), int(parts[3])
            ap = read_admin_power_data()
            sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
            btn_rows = sm.get("b") if isinstance(sm.get("b"), list) else []
            if 0 <= r_idx < len(btn_rows) and isinstance(btn_rows[r_idx], list):
                if 0 <= c_idx < len(btn_rows[r_idx]):
                    btn_rows[r_idx].pop(c_idx)
                    if not btn_rows[r_idx]:
                        btn_rows.pop(r_idx)
            if btn_rows:
                sm["b"] = btn_rows
            else:
                sm.pop("b", None)
            if sm:
                ap["sm"] = sm
            else:
                ap.pop("sm", None)
            write_admin_power_data(ap)
            # Refresh view
            _, _, new_rows = ap_get_start_message_data()
            if not new_rows:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No Start Message buttons remaining.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|sm")]]
                    ),
                )
                return
            kb_rows = []
            for ri, row in enumerate(new_rows):
                for ci, btn in enumerate(row):
                    if isinstance(btn, list) and len(btn) == 2:
                        kb_rows.append(
                            [
                                InlineKeyboardButton(btn[0], url=btn[1]),
                                InlineKeyboardButton(
                                    "🗑 Delete",
                                    callback_data=f"ap|sm_bdel|{ri}|{ci}",
                                ),
                            ]
                        )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|sm")])
            await safe_edit_message(
                cb.message,
                "<b>👁 Saved Start Message Buttons:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        # --- Global Files ---
        if action == "gf":
            await safe_answer(cb)
            st["ap_step"] = None
            st["ap_gf_pos"] = None
            txt, kb = build_ap_global_files_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gf_save" and len(parts) >= 3:
            pos = parts[2]
            if LOG_CHANNEL_ID is None:
                await safe_answer(
                    cb, "⚠️ LOG_CHANNEL_ID is not set in config.json!", alert=True
                )
                return
            await safe_answer(cb)
            st["ap_step"] = "ap_gf_save"
            st["ap_gf_pos"] = pos
            lbl = "Up" if pos == "up" else "Down"
            if cb.message:
                await cb.message.reply_text(
                    f"<b>📨 Please forward a message from Log Channel (<code>{LOG_CHANNEL_ID}</code>) to save as Global {lbl}:</b>"
                )
            return

        if action == "gf_del" and len(parts) >= 3:
            pos = parts[2]
            key = "u" if pos == "up" else "d"
            lbl = "Up" if pos == "up" else "Down"
            ap = read_admin_power_data()
            gf = ap.get("gf") if isinstance(ap.get("gf"), dict) else {}
            if key in gf:
                gf.pop(key, None)
                if gf:
                    ap["gf"] = gf
                else:
                    ap.pop("gf", None)
                write_admin_power_data(ap)
                await safe_answer(cb, f"Global {lbl} deleted.")
            else:
                await safe_answer(cb, f"Global {lbl} is not set.", alert=True)
            txt, kb = build_ap_global_files_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gf_edit" and len(parts) >= 3:
            pos = parts[2]
            mid = ap_get_global_file_id(pos)
            lbl = "Up" if pos == "up" else "Down"
            if not mid:
                await safe_answer(cb, f"⚠️ Global {lbl} is not saved yet.", alert=True)
                return
            await safe_answer(cb)
            st["ap_gf_pos"] = pos
            txt, kb = await build_ap_gf_edit_menu(client, pos)
            if txt and kb:
                await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gfe_media" and len(parts) >= 3:
            pos = parts[2]
            lbl = "Up" if pos == "up" else "Down"
            await safe_answer(cb)
            st["ap_step"] = "ap_gfe_media"
            st["ap_gf_pos"] = pos
            if cb.message:
                await cb.message.reply_text(
                    f"<b>🖼 Send or forward a Video, Photo, Sticker, or File to set on Global {lbl}:</b>"
                )
            return

        if action == "gfe_cap" and len(parts) >= 3:
            pos = parts[2]
            lbl = "Up" if pos == "up" else "Down"
            await safe_answer(cb)
            st["ap_step"] = "ap_gfe_cap"
            st["ap_gf_pos"] = pos
            if cb.message:
                await cb.message.reply_text(
                    f"<b>📝 Send or forward the caption/text for Global {lbl} (will be copied verbatim):</b>"
                )
            return

        if action == "gfe_delmedia" and len(parts) >= 3:
            pos = parts[2]
            mid = ap_get_global_file_id(pos)
            if not mid or LOG_CHANNEL_ID is None:
                await safe_answer(cb, "⚠️ Not available.", alert=True)
                return
            try:
                old_msg = await client.get_messages(LOG_CHANNEL_ID, mid)
                cap_html = _extract_html_caption_or_text(old_msg) if old_msg else ""
                if not cap_html:
                    await safe_answer(
                        cb,
                        "⚠️ Message has no caption/text. Add a caption first or use Delete Up/Down.",
                        alert=True,
                    )
                    return
                # Telegram does not allow removing media into text via edit; replace with text message
                new_msg = await client.send_message(LOG_CHANNEL_ID, cap_html)
                ap = read_admin_power_data()
                gf = ap.get("gf") if isinstance(ap.get("gf"), dict) else {}
                gf["u" if pos == "up" else "d"] = new_msg.id
                ap["gf"] = gf
                write_admin_power_data(ap)
                await safe_answer(cb, "Media deleted (kept caption as text).")
            except Exception as e:
                await safe_answer(cb, f"Failed: {e}", alert=True)
            txt, kb = await build_ap_gf_edit_menu(client, pos)
            if txt and kb:
                await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gfe_delcap" and len(parts) >= 3:
            pos = parts[2]
            mid = ap_get_global_file_id(pos)
            if not mid or LOG_CHANNEL_ID is None:
                await safe_answer(cb, "⚠️ Not available.", alert=True)
                return
            try:
                old_msg = await client.get_messages(LOG_CHANNEL_ID, mid)
                if _message_has_media(old_msg):
                    await client.edit_message_caption(LOG_CHANNEL_ID, mid, "")
                    await safe_answer(cb, "Caption deleted.")
                else:
                    await safe_answer(
                        cb,
                        "⚠️ Text-only message cannot have empty text. Use Delete Up/Down instead.",
                        alert=True,
                    )
            except Exception as e:
                await safe_answer(cb, f"Failed: {e}", alert=True)
            txt, kb = await build_ap_gf_edit_menu(client, pos)
            if txt and kb:
                await safe_edit_message(cb.message, txt, kb)
            return

        # --- Ban / Unban ---
        if action == "ban":
            await safe_answer(cb)
            st["ap_step"] = "ap_ban"
            if cb.message:
                await cb.message.reply_text(
                    "<b>🚫 Send User ID(s) to BAN (comma-separated for multiple):</b>"
                )
            return

        if action == "unban":
            await safe_answer(cb)
            st["ap_step"] = "ap_unban"
            if cb.message:
                await cb.message.reply_text(
                    "<b>✅ Send User ID(s) to UNBAN (comma-separated for multiple):</b>"
                )
            return

        # --- Auto Delete ---
        if action == "ad":
            await safe_answer(cb)
            st["ap_step"] = "ap_ad_custom"
            txt, kb = build_ap_auto_delete_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "ad_set" and len(parts) >= 3:
            sec = int(parts[2])
            ap = read_admin_power_data()
            if sec > 0:
                ap["ad"] = sec
            else:
                ap.pop("ad", None)
            write_admin_power_data(ap)
            await safe_answer(cb, f"Auto Delete: {format_seconds_human(sec)}")
            txt, kb = build_ap_auto_delete_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        # --- Allow User ---
        if action == "au":
            await safe_answer(cb)
            st["ap_step"] = None
            txt, kb = build_ap_allow_user_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "au_tog" and len(parts) >= 3:
            key = parts[2]
            if key in ("r", "ad", "io", "gf"):
                await safe_answer(cb)
                ap = read_admin_power_data()
                raw_au = ap.get("au") if isinstance(ap.get("au"), dict) else {}
                cur = raw_au.get(key, True) is not False
                if cur:
                    raw_au[key] = False
                else:
                    raw_au.pop(key, None)
                if raw_au:
                    ap["au"] = raw_au
                else:
                    ap.pop("au", None)
                write_admin_power_data(ap)
            txt, kb = build_ap_allow_user_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        # --- Group Management (Auto-Admin Request + Group Detail) ---
        if action == "grp_act" and len(parts) >= 4:
            g_act = parts[2]  # c / d / b
            g_id = _parse_channel_id(parts[3])
            if g_id is None:
                await safe_answer(cb, "Invalid group ID.", alert=True)
                return
            g_name = str(g_id)
            g_link = ""
            try:
                ch = await client.get_chat(g_id)
                g_name = str(getattr(ch, "title", None) or g_id)
                if getattr(ch, "username", None):
                    g_link = f"https://t.me/{ch.username}"
                elif getattr(ch, "invite_link", None):
                    g_link = str(ch.invite_link)
            except Exception:
                pass
            if g_act == "c":
                ap_set_group_status(g_id, g_name, g_link, "c")
                await safe_answer(cb, "Group connected!")
                await safe_edit_message(
                    cb.message,
                    f"<b>✅ Group Connected!</b>\n<b>• Name: {html.escape(g_name)}</b>\n<b>• ID: <code>{g_id}</code></b>",
                )
            elif g_act == "b":
                ap_set_group_status(g_id, g_name, g_link, "b")
                await safe_answer(cb, "Group blocked!")
                await safe_edit_message(
                    cb.message,
                    f"<b>🚫 Group Blocked!</b>\n<b>• Name: {html.escape(g_name)}</b>\n<b>• ID: <code>{g_id}</code></b>",
                )
            else:
                ap_set_group_status(g_id, g_name, g_link, "d")
                await safe_answer(cb, "Group deleted!")
                await safe_edit_message(
                    cb.message,
                    f"<b>🗑 Group Removed (cannot use bot)!</b>\n<b>• Name: {html.escape(g_name)}</b>\n<b>• ID: <code>{g_id}</code></b>",
                )
            return

        if action == "gd":
            await safe_answer(cb)
            st["ap_step"] = None
            txt, kb = build_ap_group_detail_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gd_add":
            await safe_answer(cb)
            st["ap_step"] = "ap_gd_forward"
            if cb.message:
                await cb.message.reply_text(
                    "<b>📨 Forward any message from the group you want to connect:</b>"
                )
            return

        if action == "gd_list":
            await safe_answer(cb)
            c_list, _ = ap_get_groups()
            if not c_list:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No connected groups saved.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|gd")]]
                    ),
                )
                return
            kb_rows: List[List[InlineKeyboardButton]] = []
            for idx, g in enumerate(c_list):
                gname = str(g.get("n") or g.get("id") or "Group")
                kb_rows.append(
                    [
                        InlineKeyboardButton(gname, callback_data=f"ap|gd_info|c|{idx}"),
                        InlineKeyboardButton("🗑 Delete", callback_data=f"ap|gd_del|c|{idx}"),
                        InlineKeyboardButton("🚫 Block", callback_data=f"ap|gd_blk|{idx}"),
                    ]
                )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|gd")])
            await safe_edit_message(
                cb.message,
                "<b>📋 Connected Group List:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        if action == "gd_blist":
            await safe_answer(cb)
            _, b_list = ap_get_groups()
            if not b_list:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No blocked groups saved.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|gd")]]
                    ),
                )
                return
            kb_rows = []
            for idx, g in enumerate(b_list):
                gname = str(g.get("n") or g.get("id") or "Group")
                kb_rows.append(
                    [
                        InlineKeyboardButton(gname, callback_data=f"ap|gd_info|b|{idx}"),
                        InlineKeyboardButton("🔓 Unblock", callback_data=f"ap|gd_ublk|{idx}"),
                        InlineKeyboardButton("✅ Connect", callback_data=f"ap|gd_con|{idx}"),
                    ]
                )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|gd")])
            await safe_edit_message(
                cb.message,
                "<b>🚫 Blocked Group List:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        if action == "gd_info" and len(parts) >= 4:
            kind = parts[2]
            idx = int(parts[3])
            c_list, b_list = ap_get_groups()
            target_list = c_list if kind == "c" else b_list
            if 0 <= idx < len(target_list):
                g = target_list[idx]
                gid = _parse_channel_id(g.get("id"))
                await safe_answer(cb)
                if gid is not None and cb.message:
                    d_txt = await fetch_group_details_text(
                        client, gid, str(g.get("n") or ""), str(g.get("l") or "")
                    )
                    await cb.message.reply_text(d_txt)
            else:
                await safe_answer(cb, "Group not found.", alert=True)
            return

        if action == "gd_del" and len(parts) >= 4:
            idx = int(parts[3])
            c_list, _ = ap_get_groups()
            if 0 <= idx < len(c_list):
                gid = _parse_channel_id(c_list[idx].get("id"))
                if gid is not None:
                    ap_set_group_status(gid, "", "", "d")
                await safe_answer(cb, "Group deleted.")
            txt, kb = build_ap_group_detail_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gd_blk" and len(parts) >= 3:
            idx = int(parts[2])
            c_list, _ = ap_get_groups()
            if 0 <= idx < len(c_list):
                g = c_list[idx]
                gid = _parse_channel_id(g.get("id"))
                if gid is not None:
                    ap_set_group_status(gid, str(g.get("n") or ""), str(g.get("l") or ""), "b")
                await safe_answer(cb, "Group blocked.")
            txt, kb = build_ap_group_detail_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gd_ublk" and len(parts) >= 3:
            idx = int(parts[2])
            _, b_list = ap_get_groups()
            if 0 <= idx < len(b_list):
                gid = _parse_channel_id(b_list[idx].get("id"))
                if gid is not None:
                    ap_set_group_status(gid, "", "", "d")
                await safe_answer(cb, "Group unblocked.")
            txt, kb = build_ap_group_detail_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "gd_con" and len(parts) >= 3:
            idx = int(parts[2])
            _, b_list = ap_get_groups()
            if 0 <= idx < len(b_list):
                g = b_list[idx]
                gid = _parse_channel_id(g.get("id"))
                if gid is not None:
                    ap_set_group_status(gid, str(g.get("n") or ""), str(g.get("l") or ""), "c")
                await safe_answer(cb, "Group connected!")
            txt, kb = build_ap_group_detail_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        # --- Broadcast / Announcement ---
        if action == "bc":
            await safe_answer(cb)
            st["ap_step"] = None
            txt, kb = build_ap_broadcast_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "bc_send":
            await safe_answer(cb)
            st["ap_step"] = "ap_bc_msg"
            if cb.message:
                await cb.message.reply_text(
                    "<b>📢 Send or forward the Broadcast / Announcement message to send to all users:</b>"
                )
            return

        # --- Filter List ---
        if action == "fl":
            await safe_answer(cb)
            st["ap_step"] = None
            txt, kb = build_ap_filter_list_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "fl_tog":
            await safe_answer(cb)
            ap = read_admin_power_data()
            fl = ap.get("fl") if isinstance(ap.get("fl"), dict) else {}
            if fl.get("on") is True:
                fl.pop("on", None)
            else:
                fl["on"] = True
            if fl:
                ap["fl"] = fl
            else:
                ap.pop("fl", None)
            write_admin_power_data(ap)
            txt, kb = build_ap_filter_list_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "fl_name":
            await safe_answer(cb)
            st["ap_step"] = "ap_fl_name"
            if cb.message:
                await cb.message.reply_text(
                    "<b>✏️ Send the new name for the Filter List button:</b>"
                )
            return

        if action == "fl_vname":
            await safe_answer(cb)
            _, cur_name = ap_get_filter_list_settings()
            ap = read_admin_power_data()
            fl = ap.get("fl") if isinstance(ap.get("fl"), dict) else {}
            has_custom = isinstance(fl.get("n"), str) and bool(fl.get("n").strip())
            rows_vn: List[List[InlineKeyboardButton]] = []
            if has_custom:
                rows_vn.append(
                    [InlineKeyboardButton("🗑 Delete Custom Name", callback_data="ap|fl_dname")]
                )
            rows_vn.append([InlineKeyboardButton("🔙 Back", callback_data="ap|fl")])
            await safe_edit_message(
                cb.message,
                f"<b>👁 Filter List Button Name:</b>\n<b>{SEP_LINE}</b>\n"
                f"<b>{html.escape(cur_name)}</b>"
                + ("" if has_custom else "\n\n<i>(Default name)</i>"),
                InlineKeyboardMarkup(rows_vn),
            )
            return

        if action == "fl_dname":
            await safe_answer(cb, "Custom button name deleted.")
            ap = read_admin_power_data()
            fl = ap.get("fl") if isinstance(ap.get("fl"), dict) else {}
            fl.pop("n", None)
            if fl:
                ap["fl"] = fl
            else:
                ap.pop("fl", None)
            write_admin_power_data(ap)
            txt, kb = build_ap_filter_list_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        # --- Force Sub Change ---
        if action == "fs":
            await safe_answer(cb)
            st["ap_step"] = None
            st["ap_fs_pending"] = None
            txt, kb = build_ap_force_sub_menu()
            await safe_edit_message(cb.message, txt, kb)
            return

        if action == "fs_add":
            await safe_answer(cb)
            st["ap_step"] = "ap_fs_forward"
            st["ap_fs_pending"] = None
            if cb.message:
                await cb.message.reply_text(
                    "<b>📨 Forward any message from the channel you want to add to Force Sub:</b>"
                )
            return

        if action == "fs_view":
            await safe_answer(cb)
            channels = ap_get_force_sub_channels()
            if not channels:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No Force Sub channels saved.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|fs")]]
                    ),
                )
                return
            kb_rows = []
            for idx, ch in enumerate(channels):
                cname = str(ch.get("n") or ch.get("id") or "Channel")
                clink = str(ch.get("l") or "").strip()
                left_btn = (
                    InlineKeyboardButton(cname, url=_normalize_url(clink))
                    if clink
                    else InlineKeyboardButton(cname, callback_data="noop")
                )
                kb_rows.append(
                    [
                        left_btn,
                        InlineKeyboardButton(
                            "🗑 Delete", callback_data=f"ap|fs_del|{idx}"
                        ),
                    ]
                )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|fs")])
            await safe_edit_message(
                cb.message,
                "<b>👁 Saved Force Sub Channels:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        if action == "fs_del" and len(parts) >= 3:
            idx = int(parts[2])
            ap = read_admin_power_data()
            fs = ap.get("fs") if isinstance(ap.get("fs"), list) else []
            if 0 <= idx < len(fs):
                fs.pop(idx)
                if fs:
                    ap["fs"] = fs
                else:
                    ap.pop("fs", None)
                write_admin_power_data(ap)
                await safe_answer(cb, "Channel deleted.")
            else:
                await safe_answer(cb, "Channel not found.", alert=True)
            channels = ap_get_force_sub_channels()
            if not channels:
                await safe_edit_message(
                    cb.message,
                    "<b>ℹ️ No Force Sub channels remaining.</b>",
                    InlineKeyboardMarkup(
                        [[InlineKeyboardButton("🔙 Back", callback_data="ap|fs")]]
                    ),
                )
                return
            kb_rows = []
            for i_c, ch in enumerate(channels):
                cname = str(ch.get("n") or ch.get("id") or "Channel")
                clink = str(ch.get("l") or "").strip()
                left_btn = (
                    InlineKeyboardButton(cname, url=_normalize_url(clink))
                    if clink
                    else InlineKeyboardButton(cname, callback_data="noop")
                )
                kb_rows.append(
                    [
                        left_btn,
                        InlineKeyboardButton(
                            "🗑 Delete", callback_data=f"ap|fs_del|{i_c}"
                        ),
                    ]
                )
            kb_rows.append([InlineKeyboardButton("🔙 Back", callback_data="ap|fs")])
            await safe_edit_message(
                cb.message,
                "<b>👁 Saved Force Sub Channels:</b>",
                InlineKeyboardMarkup(kb_rows),
            )
            return

        await safe_answer(cb)
        return

    # ---------- Isolated Filter ID Link Back Button ----------
    if data.startswith("fiso|"):
        await safe_answer(cb)
        parts = data.split("|")
        path_s = parts[1] if len(parts) > 1 else ""
        jump_s = int(parts[2]) if len(parts) > 2 else 1
        p_list = _str_to_path(path_s)
        iso_text, iso_kb = render_single_isolated_button_view(p_list, jump=jump_s)
        await safe_edit_message(cb.message, iso_text, iso_kb)
        return

    # ---------- Bot 1 ID Options (All Video Send -> Episode List -> Quality) ----------
    if data.startswith("b1opt|"):
        parts = data.split("|")
        if len(parts) < 3:
            await safe_answer(cb)
            return
        action = parts[1]
        s_key = parts[2]
        sess = BOT1_ID_MENU_SESSIONS.get((user_id, s_key))
        if not sess:
            await safe_answer(
                cb, "⚠️ This menu has expired. Please try again.", alert=True
            )
            return

        unique_id: str = sess["unique_id"]
        name: str = sess["name"]
        all_ids: List[int] = sess["all_ids"]
        qualities: Dict[str, List[int]] = sess["qualities"]
        episodes: Dict[str, List[int]] = sess["episodes"]
        back_cb: str = sess["back_cb"]

        if action == "all":
            await safe_answer(cb)
            if not allowed:
                await send_non_allowed_user_log(
                    client,
                    cb.from_user,
                    "Time Link Created (All Videos)",
                    f"Item: {name} | ID: {unique_id}",
                )
            if cb.message:
                await handle_button_temp_link_prompt(
                    client,
                    user_id,
                    cb.message,
                    unique_id,
                    custom_msg_ids=all_ids,
                    custom_label=f"{name} [All Video Send]",
                )
            return

        if action == "ep":
            await safe_answer(cb)
            ep_names = list(episodes.keys())
            if not ep_names:
                await safe_answer(cb, "No episodes found.", alert=True)
                return
            sess["ep_names"] = ep_names
            req_page = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
            req_jump = int(parts[4]) if len(parts) > 4 and parts[4].isdigit() else 1
            ep_slice, ep_start, ep_page, _, ep_total_pages, _, ep_nav_rows = (
                paginate_items_with_jump(
                    ep_names,
                    page=req_page,
                    jump=req_jump,
                    per_page=FILTER_PER_PAGE,
                    prev_cb_builder=lambda pv, j: f"b1opt|ep|{s_key}|{pv}|{j}",
                    next_cb_builder=lambda nx, j: f"b1opt|ep|{s_key}|{nx}|{j}",
                    jump_cb_builder=lambda pg, s: f"b1opt|ep|{s_key}|{pg}|{s}",
                )
            )
            ep_lines = [
                f"{ep_start + off + 1}. {ep_lbl}" for off, ep_lbl in enumerate(ep_slice)
            ]
            rows: List[List[InlineKeyboardButton]] = []
            for off, ep_lbl in enumerate(ep_slice):
                idx = ep_start + off
                rows.append(
                    [
                        InlineKeyboardButton(
                            f"{idx + 1}. {ep_lbl}",
                            callback_data=f"b1pick|ep|{s_key}|{idx}",
                        )
                    ]
                )
            rows.extend(ep_nav_rows)
            rows.append(
                [InlineKeyboardButton("🔙 Back", callback_data=f"b1opt|root|{s_key}")]
            )
            sub_hdr = f"Page {ep_page + 1}/{ep_total_pages} | Total: {len(ep_names)}"
            txt = format_numbered_items_message(
                header_title=f"📺 {name}",
                subtitle=sub_hdr,
                numbered_lines=ep_lines,
            )
            await safe_edit_message(cb.message, txt, InlineKeyboardMarkup(rows))
            return

        if action == "q":
            await safe_answer(cb)
            q_names = list(qualities.keys())
            if not q_names:
                await safe_answer(cb, "No qualities found.", alert=True)
                return
            sess["q_names"] = q_names
            req_page = int(parts[3]) if len(parts) > 3 and parts[3].isdigit() else 0
            req_jump = int(parts[4]) if len(parts) > 4 and parts[4].isdigit() else 1
            q_slice, q_start, q_page, _, q_total_pages, _, q_nav_rows = (
                paginate_items_with_jump(
                    q_names,
                    page=req_page,
                    jump=req_jump,
                    per_page=FILTER_PER_PAGE,
                    prev_cb_builder=lambda pv, j: f"b1opt|q|{s_key}|{pv}|{j}",
                    next_cb_builder=lambda nx, j: f"b1opt|q|{s_key}|{nx}|{j}",
                    jump_cb_builder=lambda pg, s: f"b1opt|q|{s_key}|{pg}|{s}",
                )
            )
            q_lines = [
                f"{q_start + off + 1}. {q_lbl}" for off, q_lbl in enumerate(q_slice)
            ]
            rows = []
            for off, q_lbl in enumerate(q_slice):
                idx = q_start + off
                rows.append(
                    [
                        InlineKeyboardButton(
                            f"{idx + 1}. {q_lbl}",
                            callback_data=f"b1pick|q|{s_key}|{idx}",
                        )
                    ]
                )
            rows.extend(q_nav_rows)
            rows.append(
                [InlineKeyboardButton("🔙 Back", callback_data=f"b1opt|root|{s_key}")]
            )
            sub_hdr = f"Page {q_page + 1}/{q_total_pages} | Total: {len(q_names)}"
            txt = format_numbered_items_message(
                header_title=f"🎬 {name}",
                subtitle=sub_hdr,
                numbered_lines=q_lines,
            )
            await safe_edit_message(cb.message, txt, InlineKeyboardMarkup(rows))
            return

        if action == "root":
            await safe_answer(cb)
            opt_lines: List[str] = ["1. All Video Send"]
            rows = [
                [
                    InlineKeyboardButton(
                        "📦 All Video Send", callback_data=f"b1opt|all|{s_key}"
                    )
                ]
            ]
            next_num = 2
            if episodes:
                opt_lines.append(f"{next_num}. Episode List")
                rows.append(
                    [
                        InlineKeyboardButton(
                            "📺 Episode List", callback_data=f"b1opt|ep|{s_key}"
                        )
                    ]
                )
                next_num += 1
            if qualities:
                opt_lines.append(f"{next_num}. Quality")
                rows.append(
                    [InlineKeyboardButton("🎬 Quality", callback_data=f"b1opt|q|{s_key}")]
                )
            if back_cb != "none":
                rows.append([InlineKeyboardButton("🔙 Back", callback_data=back_cb)])
            txt = format_numbered_items_message(
                header_title=f"✨ {name}",
                subtitle="Select an option below:",
                numbered_lines=opt_lines,
            )
            await safe_edit_message(cb.message, txt, InlineKeyboardMarkup(rows))
            return

    if data.startswith("b1pick|"):
        _, kind, sk, idx_s = data.split("|", 3)
        s_obj = BOT1_ID_MENU_SESSIONS.get((user_id, sk))
        if not s_obj:
            await safe_answer(cb, "⚠️ Menu expired.", alert=True)
            return
        await safe_answer(cb)
        idx = int(idx_s)
        unique_id = s_obj["unique_id"]
        name = s_obj["name"]
        if kind == "q":
            q_names: List[str] = s_obj.get("q_names") or []
            if 0 <= idx < len(q_names) and cb.message:
                q_lbl = q_names[idx]
                q_ids = s_obj["qualities"].get(q_lbl, [])
                if not allowed:
                    await send_non_allowed_user_log(
                        client,
                        cb.from_user,
                        "Time Link Created (Quality)",
                        f"Item: {name} [{q_lbl}] | ID: {unique_id}",
                    )
                await handle_button_temp_link_prompt(
                    client,
                    user_id,
                    cb.message,
                    unique_id,
                    custom_msg_ids=q_ids,
                    custom_label=f"{name} [{q_lbl}]",
                )
        elif kind == "ep":
            ep_names: List[str] = s_obj.get("ep_names") or []
            if 0 <= idx < len(ep_names) and cb.message:
                ep_lbl = ep_names[idx]
                ep_ids = s_obj["episodes"].get(ep_lbl, [])
                if not allowed:
                    await send_non_allowed_user_log(
                        client,
                        cb.from_user,
                        "Time Link Created (Episode)",
                        f"Item: {name} — {ep_lbl} | ID: {unique_id}",
                    )
                await handle_button_temp_link_prompt(
                    client,
                    user_id,
                    cb.message,
                    unique_id,
                    custom_msg_ids=ep_ids,
                    custom_label=f"{name} — {ep_lbl}",
                )
        return

    # ---------- Search pagination & jump ----------
    if data.startswith("fsrpage|"):
        await safe_answer(cb)
        parts = data.split("|")
        mode = parts[1] if allowed else "view"
        page_s = int(parts[2])
        jump_s = int(parts[3]) if len(parts) > 3 else st.get("filter_jump", 1)
        st["filter_jump"] = jump_s
        q = _get_search_msg_query(cb.message, st.get("last_search_query") or "")
        text, kb = render_search_results_page(q, page_s, mode=mode, jump=jump_s)
        if cb.message and cb.message.chat and cb.message.chat.type != ChatType.PRIVATE and kb:
            _, fl_btn_name = ap_get_filter_list_settings()
            kb_rows = list(kb.inline_keyboard) if kb.inline_keyboard else []
            kb_rows.append(
                [InlineKeyboardButton(fl_btn_name, callback_data="ap_view_all_list")]
            )
            kb = InlineKeyboardMarkup(kb_rows)
        await safe_edit_message(cb.message, text, kb)
        _save_search_msg_ctx(cb.message, q)
        return

    # ---------- Filter pages, sub-buttons, click & jump ----------
    if data.startswith("fpage|"):
        await safe_answer(cb)
        parts = data.split("|")
        page_s = int(parts[2])
        jump_s = int(parts[3]) if len(parts) > 3 else st.get("filter_jump", 1)
        st["filter_jump"] = jump_s
        list_text, list_kb = render_filter_buttons_page(
            page_s, mode="view", jump=jump_s
        )
        if list_text and list_kb:
            await safe_edit_message(cb.message, list_text, list_kb)
        return

    if data.startswith("fsub|"):
        await safe_answer(cb)
        parts = data.split("|")
        mode = parts[1] if allowed else "view"
        cat_key = parts[2]
        path_s = parts[3]
        page_s = int(parts[4])
        jump_s = int(parts[5]) if len(parts) > 5 else st.get("filter_jump", 1)
        root_part = parts[6] if len(parts) > 6 else "root"
        root_path_s = "" if root_part in ("root", "search", "") else root_part
        if root_part == "search" and cat_key == "none":
            cat_key = "search"
        st["filter_jump"] = jump_s
        p_list = _str_to_path(path_s)
        ck = None if cat_key == "none" else cat_key
        msg_key_fsub = (cb.message.chat.id, cb.message.id) if (cb.message and cb.message.chat and cb.message.id) else None
        sr_root_fsub = SEARCH_MSG_ROOT.get(msg_key_fsub) if msg_key_fsub else None
        eff_sr_path = sr_root_fsub[0] if sr_root_fsub else st.get("search_root_path")
        eff_sr_page = sr_root_fsub[1] if sr_root_fsub else st.get("search_root_page", 0)
        text, kb = render_node_list_page(
            p_list,
            page=page_s,
            mode=mode,
            category_key=ck,
            jump=jump_s,
            root_path_s="search" if root_part == "search" else root_path_s,
            search_root_path=eff_sr_path,
            search_root_page=eff_sr_page,
            nav_pages=st.setdefault("nav_pages", {}),
        )
        await safe_edit_message(cb.message, text, kb)
        return

    if data.startswith("fbtn|"):
        if allowed and has_any_command_mode(st):
            await safe_answer(
                cb,
                "⚠️ Turn off all command modes before using filter buttons.",
                alert=True,
            )
            return

        await safe_answer(cb)
        parts = data.split("|")
        cat_key = parts[1]
        page_s = int(parts[2])
        path_s = parts[3]
        jump_s = int(parts[4]) if len(parts) > 4 else st.get("filter_jump", 1)
        root_part = parts[5] if len(parts) > 5 else "root"
        root_path_s = "" if root_part in ("root", "search", "") else root_part

        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        node = get_node_by_path(f_data.get("b", []), p_list)
        if not node or not cb.message:
            return

        msg_key_fbtn = (cb.message.chat.id, cb.message.id) if (cb.message and cb.message.chat and cb.message.id) else None
        if cat_key == "search":
            st["search_root_path"] = list(p_list)
            st["search_root_page"] = page_s
            if msg_key_fbtn:
                SEARCH_MSG_ROOT[msg_key_fbtn] = (list(p_list), page_s)
        elif root_part != "search":
            st["search_root_path"] = None

        sr_root_fbtn = SEARCH_MSG_ROOT.get(msg_key_fbtn) if msg_key_fbtn else None
        eff_sr_path_b = sr_root_fbtn[0] if (sr_root_fbtn and (cat_key == "search" or root_part == "search")) else st.get("search_root_path")
        eff_sr_page_b = sr_root_fbtn[1] if (sr_root_fbtn and (cat_key == "search" or root_part == "search")) else st.get("search_root_page", 0)

        nav_pages = st.setdefault("nav_pages", {})
        if cat_key == "none" and root_part == "root":
            nav_pages["root"] = page_s
        elif len(p_list) > 1:
            nav_pages[_path_to_str(p_list[:-1])] = page_s

        nav_root_s = "search" if root_part == "search" else root_path_s
        if node.get("subs"):
            text, kb = render_node_list_page(
                p_list,
                page=0,
                mode="view",
                category_key=None,
                jump=jump_s,
                root_path_s=nav_root_s,
                search_root_path=eff_sr_path_b,
                search_root_page=eff_sr_page_b,
                nav_pages=nav_pages,
            )
            await safe_edit_message(cb.message, text, kb)
            return

        linked_val = node.get("id")
        if not linked_val:
            return

        back_cb = _button_list_back_cb(
            cat_key,
            page_s,
            p_list,
            mode="view",
            jump=jump_s,
            root_path_s=nav_root_s,
            search_root_path=eff_sr_path_b,
            search_root_page=eff_sr_page_b,
            nav_pages=nav_pages,
        )
        clean_title = display_clean_title(node["title"])

        if not allowed:
            await send_non_allowed_user_log(
                client,
                cb.from_user,
                "Opened Filter Target",
                f"Button: {clean_title} | Target: {linked_val}",
            )

        if _is_url_target(linked_val):
            await show_bot1_id_options_or_direct_link(
                client,
                user_id,
                cb.message,
                linked_val,
                back_cb,
                full_title=clean_title,
            )
            return

        if node.get("direct"):
            if not allowed:
                await send_non_allowed_user_log(
                    client,
                    cb.from_user,
                    "Time Link Created (Direct)",
                    f"Button: {clean_title} | ID: {linked_val}",
                )
            await handle_button_temp_link_prompt(
                client,
                user_id,
                cb.message,
                linked_val,
                custom_label=clean_title,
            )
        else:
            await show_bot1_id_options_or_direct_link(
                client,
                user_id,
                cb.message,
                linked_val,
                back_cb,
                full_title=clean_title,
            )
        return

    # ---------- Filter Mode Edit (Allowed Users Only) ----------
    if data == "fe_search_open":
        await safe_answer(cb)
        st["search_mode"] = "edit"
        if cb.message:
            await cb.message.reply_text(
                "<b>🔍 Send the filter button name you want to search &amp; edit:</b>"
            )
        return

    if data == "fe_open_menu":
        if not st.get("filter_mode"):
            await safe_answer(cb, "⚠️ Enable /filter first.", alert=True)
            return
        await safe_answer(cb)
        list_text, list_kb = render_filter_buttons_page(page=0, mode="edit", jump=1)
        if cb.message:
            if list_text and list_kb:
                await cb.message.reply_text(list_text, reply_markup=list_kb)
            else:
                await cb.message.reply_text(
                    "<b>ℹ️ No filter buttons available to edit.</b>"
                )
        return

    if data.startswith("fepage|"):
        await safe_answer(cb)
        parts = data.split("|")
        page_s = int(parts[2])
        jump_s = int(parts[3]) if len(parts) > 3 else st.get("filter_jump", 1)
        st["filter_jump"] = jump_s
        list_text, list_kb = render_filter_buttons_page(
            page_s, mode="edit", jump=jump_s
        )
        if list_text and list_kb:
            await safe_edit_message(cb.message, list_text, list_kb)
        return

    if data.startswith("febtn|"):
        await safe_answer(cb)
        parts = data.split("|")
        cat_key = parts[1]
        page_s = int(parts[2])
        path_s = parts[3]
        jump_s = int(parts[4]) if len(parts) > 4 else st.get("filter_jump", 1)
        root_part = parts[5] if len(parts) > 5 else "root"
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        node = get_node_by_path(f_data.get("b", []), p_list)
        if node and cb.message:
            st["filter_edit_meta"] = {
                "cat_key": cat_key,
                "page_s": page_s,
                "path_s": path_s,
                "jump_s": jump_s,
                "root_path_s": root_part,
            }
            txt, kb = render_filter_node_edit_menu(
                node,
                path_s,
                cat_key=cat_key,
                page_s=page_s,
                jump_s=jump_s,
                root_path_s=root_part,
            )
            await safe_edit_message(cb.message, txt, kb)
        return

    if data.startswith("fe_title|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        st["filter_edit_path"] = _str_to_path(path_s)
        st["filter_edit_step"] = "awaiting_filter_title"
        if cb.message:
            await cb.message.reply_text("<b>✏️ Send the new Title for this button:</b>")
        return

    if data.startswith("fe_id|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        st["filter_edit_path"] = _str_to_path(path_s)
        st["filter_edit_step"] = "awaiting_filter_id"
        if cb.message:
            await cb.message.reply_text(
                "<b>🔗 Send the new ID or Link (send none to remove):</b>"
            )
        return

    if data.startswith("fe_addsub|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        st["filter_edit_path"] = _str_to_path(path_s)
        st["filter_edit_step"] = "awaiting_filter_sub"
        if cb.message:
            await cb.message.reply_text(
                "<b>➕ Send sub-buttons (both / and &gt; supported):</b>"
            )
        return

    if data.startswith("fe_getlink|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        node = get_node_by_path(f_data.get("b", []), p_list)
        bot1_uname = await ensure_bot_username(client)
        if node and cb.message:
            uid = str(node.get("uid") or "").strip()
            if uid and bot1_uname:
                link = f"https://t.me/{bot1_uname}?start={uid}"
                await cb.message.reply_text(
                    f"<b>🔗 Link for {html.escape(display_clean_title(node['title']))}:</b>\n"
                    f"<code>{html.escape(link)}</code>"
                )
            else:
                await cb.message.reply_text("<b>⚠️ No ID found for this button.</b>")
        return

    if data.startswith("fe_chg_uid|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        root_list = f_data.get("b", [])
        node = get_node_by_path(root_list, p_list)
        bot1_uname = await ensure_bot_username(client)
        if node and cb.message:
            used_uids = _collect_all_filter_uids(root_list)
            old_u = str(node.get("uid") or "").strip()
            if old_u:
                used_uids.discard(old_u)
            new_u = generate_shortest_unique_id(used_uids, require_digit=True)
            node["uid"] = new_u
            write_filter_data({"b": root_list})
            link = (
                f"https://t.me/{bot1_uname}?start={new_u}" if bot1_uname else new_u
            )
            await cb.message.reply_text(
                f"<b>🔄 ID changed:</b> <code>{html.escape(old_u)}</code> → <code>{html.escape(new_u)}</code>\n"
                f"<b>🔗 New Link:</b> <code>{html.escape(link)}</code>"
            )
            meta = st.get("filter_edit_meta") or {}
            txt, kb = render_filter_node_edit_menu(
                node,
                path_s,
                cat_key=meta.get("cat_key", "none"),
                page_s=meta.get("page_s", 0),
                jump_s=meta.get("jump_s", 1),
                root_path_s=meta.get("root_path_s", "root"),
            )
            await safe_edit_message(cb.message, txt, kb)
        return

    if data.startswith("fe_code|"):
        await safe_answer(cb)
        path_s = data.split("|", 1)[1]
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        node = get_node_by_path(f_data.get("b", []), p_list)
        if node and cb.message:
            code_str = build_node_reconstruct_code(node)
            await cb.message.reply_text(
                f"<b>📋 Button Code:</b>\n<code>{html.escape(code_str)}</code>"
            )
        return

    if data.startswith("fe_del_ask|"):
        await safe_answer(cb)
        parts = data.split("|")
        cat_key = parts[1]
        page_s = int(parts[2])
        path_s = parts[3]
        jump_s = int(parts[4]) if len(parts) > 4 else 1
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        node = get_node_by_path(f_data.get("b", []), p_list)
        if not node or not cb.message:
            return
        meta = st.get("filter_edit_meta") or {}
        root_part = meta.get("root_path_s", "root")
        cancel_cb = f"febtn|{cat_key}|{page_s}|{path_s}|{jump_s}|{root_part}"
        confirm_kb = InlineKeyboardMarkup(
            [
                [
                    InlineKeyboardButton(
                        "✅ OK",
                        callback_data=f"fe_del_ok|{cat_key}|{page_s}|{path_s}|{jump_s}",
                    ),
                    InlineKeyboardButton("❌ Cancel", callback_data=cancel_cb),
                ]
            ]
        )
        await safe_edit_message(
            cb.message,
            f"<b>⚠️ Are you sure you want to delete button {html.escape(display_clean_title(node['title']))}?</b>",
            confirm_kb,
        )
        return

    if data.startswith("fe_del_ok|"):
        await safe_answer(cb)
        parts = data.split("|")
        cat_key = parts[1]
        page_s = int(parts[2])
        path_s = parts[3]
        jump_s = int(parts[4]) if len(parts) > 4 else 1
        p_list = _str_to_path(path_s)
        f_data = read_filter_data()
        root_list = f_data.get("b", [])
        deleted = delete_node_by_path(root_list, p_list)
        if deleted:
            write_filter_data({"b": root_list})

        if len(p_list) > 1:
            parent_path = p_list[:-1]
            parent_node = get_node_by_path(root_list, parent_path)
            if parent_node and cb.message:
                parent_s = _path_to_str(parent_path)
                meta = st.get("filter_edit_meta") or {}
                txt, kb = render_filter_node_edit_menu(
                    parent_node,
                    parent_s,
                    cat_key=cat_key,
                    page_s=0,
                    jump_s=jump_s,
                    root_path_s=meta.get("root_path_s", "root"),
                )
                await safe_edit_message(cb.message, txt, kb)
                return

        if cat_key == "search":
            q = st.get("last_search_query") or ""
            text, kb = render_search_results_page(q, page_s, mode="edit", jump=jump_s)
            await safe_edit_message(cb.message, text, kb)
        else:
            list_text, list_kb = render_filter_buttons_page(
                page_s, mode="edit", jump=jump_s
            )
            if list_text and list_kb:
                await safe_edit_message(cb.message, list_text, list_kb)
            else:
                await safe_edit_message(
                    cb.message, "<b>ℹ️ No filter buttons remaining.</b>"
                )
        return

    await safe_answer(cb)

    if data == "noop":
        return

    # ---------- /edit_id pagination & jump actions (Allowed Users Only) ----------
    if data.startswith("e_page|"):
        _, uid, page_s, jump_s = data.split("|", 3)
        page, jump = int(page_s), int(jump_s)
        st["edit_id"] = uid
        st["edit_page"] = page
        st["edit_jump"] = jump
        text, kb = render_edit_page(uid, page, jump)
        await safe_edit_message(cb.message, text, kb)
        return

    if data.startswith("e_jump|"):
        _, uid, page_s, jump_s = data.split("|", 3)
        page, jump = int(page_s), int(jump_s)
        st["edit_id"] = uid
        st["edit_page"] = page
        st["edit_jump"] = jump
        text, kb = render_edit_page(uid, page, jump)
        await safe_edit_message(cb.message, text, kb)
        return

    if data.startswith("e_rename|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        st["edit_pending_new_name"] = None
        has_fwd = st.get("edit_forwarded_msg") is not None
        if has_fwd:
            st["edit_step"] = "awaiting_new_name"
            if cb.message:
                await cb.message.reply_text(
                    f"<b>✏️ Send the new ID Name for <code>{html.escape(uid)}</code></b>\n"
                    "<b>(Or choose a button below to change the ID — the pinned channel message will update automatically):</b>",
                    reply_markup=InlineKeyboardMarkup(
                        [
                            [
                                InlineKeyboardButton(
                                    "🎲 New Random ID", callback_data=f"e_rand_id|{uid}"
                                ),
                                InlineKeyboardButton(
                                    "🔤 Custom ID", callback_data=f"e_custom_id|{uid}"
                                ),
                            ]
                        ]
                    ),
                )
        else:
            st["edit_forwarded_msg"] = None
            st["edit_step"] = "awaiting_edit_forward_msg"
            if cb.message:
                await cb.message.reply_text(
                    f"<b>📨 Please forward the channel message for ID <code>{html.escape(uid)}</code>:</b>\n"
                    "<b>(After forwarding, send the new ID Name; you can also change the ID.)</b>"
                )
        return

    if data.startswith("e_rand_id|"):
        uid = data.split("|", 1)[1]
        r_slot, r_rec, d = find_record_across_stores(uid)
        recs = d.get("records", {})
        if r_slot is None or r_rec is None or uid not in recs:
            return
        entry = _normalize_entry(uid, recs[uid])
        if st.get("edit_pending_new_name"):
            entry["name"] = st["edit_pending_new_name"]
        new_uid = generate_unique_id_for_channel(r_slot, set(recs.keys()))
        del recs[uid]
        recs[new_uid] = entry
        if d.get("active_id") == uid:
            d["active_id"] = new_uid
        sync_ok, sync_info = await _sync_channel_pin_message(
            client, new_uid, entry, st.get("edit_forwarded_msg")
        )
        recs[new_uid] = entry
        write_json_data_for_slot(d, r_slot)
        st["edit_id"] = new_uid
        st["edit_step"] = None
        st["edit_forwarded_msg"] = None
        st["edit_pending_new_name"] = None
        page_text, kb = render_edit_page(
            new_uid, st.get("edit_page", 0), st.get("edit_jump", 1)
        )
        if cb.message:
            await cb.message.reply_text(
                f"<b>🎲 ID changed: <code>{html.escape(uid)}</code> → <code>{html.escape(new_uid)}</code></b>\n"
                f"<b>🏷 Name: {html.escape(entry['name'])}</b>\n"
                f"<b>📌 {html.escape(sync_info)}</b>"
            )
            await cb.message.reply_text(page_text, reply_markup=kb)
        return

    if data.startswith("e_custom_id|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        st["edit_step"] = "awaiting_custom_alnum_id"
        if cb.message:
            await cb.message.reply_text(
                "<b>🔤 Send a new ID (at least 4 chars, letters or letters+numbers, not digits-only):</b>"
            )
        return

    if data.startswith("e_setactive|"):
        uid = data.split("|", 1)[1]
        sa_slot, sa_rec, d = find_record_across_stores(uid)
        if sa_slot is not None and sa_rec is not None:
            d["active_id"] = uid
            write_json_data_for_slot(d, sa_slot)
            if cb.message:
                await cb.message.reply_text(
                    f"<b>📌 Active ID for Channel {sa_slot:02d} set to: {html.escape(uid)}</b>"
                )
        return

    if data.startswith("e_addmids|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        st["edit_step"] = "awaiting_add_msg_ids"
        if cb.message:
            await cb.message.reply_text(
                "<b>➕ Send Channel Message IDs or ranges to add:</b>\n"
                "<b>• Example: <code>10-20, 25, 42, 18</code> or <code>add - 10-20,25,42,18</code></b>"
            )
        return

    if data.startswith("e_setorder|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        st["edit_step"] = "awaiting_set_msg_order"
        if cb.message:
            await cb.message.reply_text(
                "<b>🔢 Send serial ordering command:</b>\n"
                "<b>• Move serials to top: <code>all 1,2,75,29,28</code></b>\n"
                "<b>• Swap serials: <code>1-3</code> or <code>3-1,8-6</code></b>\n"
                "<b>• Move above target serial: <code>20u-13</code></b>"
            )
        return

    if data.startswith("e_delserials|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        st["edit_step"] = "awaiting_del_serials"
        if cb.message:
            await cb.message.reply_text(
                "<b>🗑 Which serial numbers of Message IDs do you want to remove?</b>\n"
                "<b>Example: 1-3, 5</b>"
            )
        return

    if data.startswith("e_clearmids|"):
        uid = data.split("|", 1)[1]
        cm_slot, cm_rec, d = find_record_across_stores(uid)
        recs = d.get("records", {})
        if cm_slot is not None and cm_rec is not None and uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            entry["message_ids"] = []
            recs[uid] = entry
            write_json_data_for_slot(d, cm_slot)
            text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await safe_edit_message(cb.message, text, kb)
        return

    if data.startswith("e_delrec_ask|"):
        uid = data.split("|", 1)[1]
        st["edit_id"] = uid
        if cb.message:
            confirm_kb = InlineKeyboardMarkup(
                [
                    [
                        InlineKeyboardButton(
                            "✅ OK", callback_data=f"e_delrec_ok|{uid}"
                        ),
                        InlineKeyboardButton(
                            "❌ Cancel",
                            callback_data=f"e_delrec_cancel|{uid}",
                        ),
                    ]
                ]
            )
            await safe_edit_message(
                cb.message,
                f"<b>⚠️ Are you sure you want to delete ID <code>{html.escape(uid)}</code>?</b>",
                confirm_kb,
            )
        return

    if data.startswith("e_delrec_cancel|"):
        uid = data.split("|", 1)[1]
        if cb.message:
            text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await safe_edit_message(cb.message, text, kb)
        return

    if data.startswith("e_delrec_ok|"):
        uid = data.split("|", 1)[1]
        dr_slot, dr_rec, d = find_record_across_stores(uid)
        recs = d.get("records", {})
        if dr_slot is not None and dr_rec is not None and uid in recs:
            del recs[uid]
            if d.get("active_id") == uid:
                d["active_id"] = None
            write_json_data_for_slot(d, dr_slot)
            if cb.message:
                await safe_edit_message(
                    cb.message, f"<b>🗑 ID <code>{html.escape(uid)}</code> deleted.</b>"
                )
        return


@app.on_message(
    filters.private
    & ~filters.command(
        [
            "start",
            "help",
            "commands",
            "create_id",
            "createid",
            "edit_id",
            "delete",
            "filter",
            "admin_power",
        ]
    )
)
async def message_router(client: Client, message: Message) -> None:
    user_id = message.from_user.id if message.from_user else None
    if not user_id:
        return

    if ap_is_banned(user_id):
        await message.reply_text("<b>🚫 You are banned from using this bot.</b>")
        return

    unjoined_mr = await get_unjoined_force_sub_channels(client, user_id)
    if unjoined_mr:
        await send_force_sub_prompt(client, message.chat.id, unjoined_mr)
        return

    allowed = is_authorized(user_id)
    st = get_state(user_id)
    text = clean_text_input(message.text or message.caption or "")
    bot1_uname = await ensure_bot_username(client)

    if not allowed:
        if text:
            await send_non_allowed_user_log(
                client,
                message.from_user,
                "Filter Search",
                f"Query: {text}",
            )
            f_data = read_filter_data()
            if f_data.get("b"):
                st["last_search_query"] = text
                res_text, res_kb = render_search_results_page(
                    text, page=0, mode="view", jump=1
                )
                await message.reply_text(res_text, reply_markup=res_kb)
            else:
                await message.reply_text(
                    f"<b>❌ No search results found for: {html.escape(text)}</b>"
                )
        return

    # ---------- /admin_power inputs ----------
    ap_step = st.get("ap_step")
    if ap_step == "ap_sm_text":
        if not text:
            await message.reply_text("<b>⚠️ Start Message text cannot be empty.</b>")
            return
        ap = read_admin_power_data()
        sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
        sm["t"] = text
        ap["sm"] = sm
        write_admin_power_data(ap)
        st["ap_step"] = None
        txt, kb = build_ap_start_msg_menu()
        await message.reply_text("<b>✅ Start Message saved!</b>")
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_sm_btn":
        ok_b, err_b, new_rows = parse_start_buttons_input(text)
        if not ok_b:
            await message.reply_text(
                f"<b>⚠️ Invalid button format!</b>\n<b>Reason: {html.escape(err_b)}</b>"
            )
            return
        ap = read_admin_power_data()
        sm = ap.get("sm") if isinstance(ap.get("sm"), dict) else {}
        existing_rows = sm.get("b") if isinstance(sm.get("b"), list) else []
        sm["b"] = existing_rows + new_rows
        ap["sm"] = sm
        write_admin_power_data(ap)
        st["ap_step"] = None
        txt, kb = build_ap_start_msg_menu()
        await message.reply_text("<b>✅ Start Message buttons added!</b>")
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_gf_save":
        pos = st.get("ap_gf_pos") or "up"
        lbl = "Up" if pos == "up" else "Down"
        fwd_chat, fwd_mid = _extract_forward_chat_and_msg_id(message)
        if not fwd_chat or not fwd_mid:
            await message.reply_text(
                "<b>⚠️ Please forward a message from the Log Channel.</b>"
            )
            return
        if LOG_CHANNEL_ID is not None and fwd_chat.id != LOG_CHANNEL_ID:
            await message.reply_text(
                f"<b>⚠️ This message is not from Log Channel (<code>{LOG_CHANNEL_ID}</code>).</b>"
            )
            return
        ap = read_admin_power_data()
        gf = ap.get("gf") if isinstance(ap.get("gf"), dict) else {}
        gf["u" if pos == "up" else "d"] = int(fwd_mid)
        ap["gf"] = gf
        write_admin_power_data(ap)
        st["ap_step"] = None
        st["ap_gf_pos"] = None
        txt, kb = build_ap_global_files_menu()
        await message.reply_text(
            f"<b>✅ Global {lbl} saved! Message ID: <code>{fwd_mid}</code></b>"
        )
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_gfe_media":
        pos = st.get("ap_gf_pos") or "up"
        mid = ap_get_global_file_id(pos)
        lbl = "Up" if pos == "up" else "Down"
        if not mid or LOG_CHANNEL_ID is None:
            st["ap_step"] = None
            await message.reply_text("<b>⚠️ Saved message or Log Channel not found.</b>")
            return
        if not _message_has_media(message):
            await message.reply_text(
                "<b>⚠️ Please send or forward a Video, Photo, Sticker, or File.</b>"
            )
            return
        try:
            old_msg = await client.get_messages(LOG_CHANNEL_ID, mid)
            keep_cap = _extract_html_caption_or_text(old_msg) if old_msg else ""
            if message.sticker or message.voice or message.video_note or not _message_has_media(old_msg):
                # Stickers/voice/video_note or text->media cannot use edit_message_media directly
                copied = await message.copy(
                    LOG_CHANNEL_ID,
                    caption=(keep_cap if (keep_cap and not message.sticker and not message.video_note) else None),
                )
                ap = read_admin_power_data()
                gf = ap.get("gf") if isinstance(ap.get("gf"), dict) else {}
                gf["u" if pos == "up" else "d"] = copied.id
                ap["gf"] = gf
                write_admin_power_data(ap)
            else:
                if message.photo:
                    media_obj = InputMediaPhoto(message.photo.file_id, caption=keep_cap or None)
                elif message.video:
                    media_obj = InputMediaVideo(message.video.file_id, caption=keep_cap or None)
                elif message.animation:
                    media_obj = InputMediaAnimation(message.animation.file_id, caption=keep_cap or None)
                elif message.audio:
                    media_obj = InputMediaAudio(message.audio.file_id, caption=keep_cap or None)
                else:
                    media_obj = InputMediaDocument(message.document.file_id, caption=keep_cap or None)
                await client.edit_message_media(LOG_CHANNEL_ID, mid, media=media_obj)
            st["ap_step"] = None
            txt, kb = await build_ap_gf_edit_menu(client, pos)
            await message.reply_text(f"<b>✅ Global {lbl} media updated!</b>")
            if txt and kb:
                await message.reply_text(txt, reply_markup=kb)
        except Exception as e:
            await message.reply_text(
                f"<b>⚠️ Failed to update media: {html.escape(str(e))}</b>"
            )
        return

    if ap_step == "ap_gfe_cap":
        pos = st.get("ap_gf_pos") or "up"
        mid = ap_get_global_file_id(pos)
        lbl = "Up" if pos == "up" else "Down"
        if not mid or LOG_CHANNEL_ID is None:
            st["ap_step"] = None
            await message.reply_text("<b>⚠️ Saved message or Log Channel not found.</b>")
            return
        new_cap_html = _extract_html_caption_or_text(message)
        if not new_cap_html:
            await message.reply_text("<b>⚠️ Please send a caption/text message.</b>")
            return
        try:
            old_msg = await client.get_messages(LOG_CHANNEL_ID, mid)
            if _message_has_media(old_msg):
                await client.edit_message_caption(LOG_CHANNEL_ID, mid, new_cap_html)
            else:
                await client.edit_message_text(LOG_CHANNEL_ID, mid, new_cap_html)
            st["ap_step"] = None
            txt, kb = await build_ap_gf_edit_menu(client, pos)
            await message.reply_text(f"<b>✅ Global {lbl} caption updated!</b>")
            if txt and kb:
                await message.reply_text(txt, reply_markup=kb)
        except Exception as e:
            await message.reply_text(
                f"<b>⚠️ Failed to update caption: {html.escape(str(e))}</b>"
            )
        return

    if ap_step in ("ap_ban", "ap_unban"):
        raw_ids = [
            int(_normalize_digits(p).strip())
            for p in re.split(r"[\s,;]+", text)
            if _normalize_digits(p).strip().isdigit()
        ]
        if not raw_ids:
            await message.reply_text(
                "<b>⚠️ Enter valid numeric User ID(s), separated by commas.</b>"
            )
            return
        ap = read_admin_power_data()
        cur_ban: List[int] = list(ap.get("ban") or [])
        if ap_step == "ap_ban":
            added: List[int] = []
            for uid_b in raw_ids:
                if uid_b not in cur_ban:
                    cur_ban.append(uid_b)
                    added.append(uid_b)
            ap["ban"] = cur_ban
            write_admin_power_data(ap)
            st["ap_step"] = None
            await message.reply_text(
                f"<b>🚫 Banned {len(added)} user(s): <code>{', '.join(str(x) for x in raw_ids)}</code></b>"
            )
        else:
            removed = [uid_u for uid_u in raw_ids if uid_u in cur_ban]
            cur_ban = [uid_x for uid_x in cur_ban if uid_x not in raw_ids]
            if cur_ban:
                ap["ban"] = cur_ban
            else:
                ap.pop("ban", None)
            write_admin_power_data(ap)
            st["ap_step"] = None
            await message.reply_text(
                f"<b>✅ Unbanned {len(removed)} user(s): <code>{', '.join(str(x) for x in raw_ids)}</code></b>"
            )
        txt, kb = build_admin_power_main_menu()
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_ad_custom":
        parsed_sec = parse_duration_to_seconds(text)
        if parsed_sec is None:
            await message.reply_text(
                "<b>⚠️ Invalid time format! Example: <code>3m</code>, <code>1h3m</code>, <code>5s</code>, or <code>off</code></b>"
            )
            return
        ap = read_admin_power_data()
        if parsed_sec > 0:
            ap["ad"] = parsed_sec
        else:
            ap.pop("ad", None)
        write_admin_power_data(ap)
        st["ap_step"] = None
        txt, kb = build_ap_auto_delete_menu()
        await message.reply_text(
            f"<b>✅ Auto Delete set to: {format_seconds_human(parsed_sec)}</b>"
        )
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_fs_forward":
        fwd_chat, _ = _extract_forward_chat_and_msg_id(message)
        if not fwd_chat:
            await message.reply_text(
                "<b>⚠️ Please forward a message from a channel.</b>"
            )
            return
        cid = _parse_channel_id(getattr(fwd_chat, "id", None))
        cname = str(getattr(fwd_chat, "title", None) or cid)
        cuname = getattr(fwd_chat, "username", None)
        if cid is None:
            await message.reply_text("<b>⚠️ Could not extract channel ID.</b>")
            return
        if cuname:
            clink = f"https://t.me/{cuname}"
            ap = read_admin_power_data()
            fs = list(ap.get("fs") or [])
            fs = [c for c in fs if _parse_channel_id(c.get("id")) != cid]
            fs.append({"id": cid, "n": cname, "l": clink})
            ap["fs"] = fs
            write_admin_power_data(ap)
            st["ap_step"] = None
            txt, kb = build_ap_force_sub_menu()
            await message.reply_text(
                f"<b>✅ Channel saved: {html.escape(cname)} (<code>{cid}</code>)</b>"
            )
            await message.reply_text(txt, reply_markup=kb)
        else:
            auto_link = ""
            try:
                ch_info = await client.get_chat(cid)
                if getattr(ch_info, "invite_link", None):
                    auto_link = str(ch_info.invite_link).strip()
            except Exception as e:
                logger.debug("Auto get_chat invite_link failed for %s: %s", cid, e)
            if not auto_link:
                try:
                    exported = await client.export_chat_invite_link(cid)
                    if exported:
                        auto_link = str(exported).strip()
                except Exception as e:
                    logger.debug("Auto export_chat_invite_link failed for %s: %s", cid, e)

            if auto_link:
                ap = read_admin_power_data()
                fs = list(ap.get("fs") or [])
                fs = [c for c in fs if _parse_channel_id(c.get("id")) != cid]
                fs.append({"id": cid, "n": cname, "l": _normalize_url(auto_link)})
                ap["fs"] = fs
                write_admin_power_data(ap)
                st["ap_step"] = None
                txt, kb = build_ap_force_sub_menu()
                await message.reply_text(
                    f"<b>✅ Private channel saved with invite link: {html.escape(cname)} (<code>{cid}</code>)</b>"
                )
                await message.reply_text(txt, reply_markup=kb)
            else:
                st["ap_fs_pending"] = {"id": cid, "n": cname}
                st["ap_step"] = "ap_fs_link"
                await message.reply_text(
                    f"<b>📌 Channel detected: {html.escape(cname)} (<code>{cid}</code>)</b>\n"
                    "<b>⚠️ Could not fetch invite link automatically (make sure bot is admin).</b>\n"
                    "<b>Send the invite link for this private channel (e.g. <code>https://t.me/+...</code>) or send <code>skip</code>:</b>"
                )
        return

    if ap_step == "ap_gd_forward":
        fwd_c, _ = _extract_forward_chat_and_msg_id(message)
        if not fwd_c:
            await message.reply_text(
                "<b>⚠️ Please forward a message from the group.</b>"
            )
            return
        gid = _parse_channel_id(getattr(fwd_c, "id", None))
        gname = str(getattr(fwd_c, "title", None) or gid)
        guname = getattr(fwd_c, "username", None)
        if gid is None:
            await message.reply_text("<b>⚠️ Could not detect group ID.</b>")
            return
        glink = f"https://t.me/{guname}" if guname else ""
        if not glink:
            try:
                ch_info = await client.get_chat(gid)
                if getattr(ch_info, "invite_link", None):
                    glink = str(ch_info.invite_link)
            except Exception:
                pass
        ap_set_group_status(gid, gname, glink, "c")
        st["ap_step"] = None
        txt_gd, kb_gd = build_ap_group_detail_menu()
        await message.reply_text(
            f"<b>✅ Group connected: {html.escape(gname)} (<code>{gid}</code>)</b>"
        )
        await message.reply_text(txt_gd, reply_markup=kb_gd)
        return

    if ap_step == "ap_bc_msg":
        users = read_users_data()
        banned_set = set(read_admin_power_data().get("ban") or [])
        targets = [u for u in users if u not in banned_set]
        if not targets:
            st["ap_step"] = None
            await message.reply_text("<b>ℹ️ No saved users found in users_data.json.</b>")
            return
        st["ap_step"] = None
        status_msg = await message.reply_text(
            f"<b>⏳ Sending broadcast to {len(targets)} user(s)...</b>"
        )
        sent_ok = 0
        failed_cnt = 0
        dead_users: Set[int] = set()
        for t_uid in targets:
            try:
                await message.copy(t_uid)
                sent_ok += 1
            except RPCError as e:
                failed_cnt += 1
                es = str(e).upper()
                if "USER_IS_BLOCKED" in es or "INPUT_USER_DEACTIVATED" in es or "PEER_ID_INVALID" in es:
                    dead_users.add(t_uid)
            except Exception:
                failed_cnt += 1
            await asyncio.sleep(0.05)
        if dead_users:
            remain = [u for u in users if u not in dead_users]
            write_users_data(remain)
        txt_bc, kb_bc = build_ap_broadcast_menu()
        await safe_edit_message(
            status_msg,
            f"<b>✅ Broadcast Completed!</b>\n"
            f"<b>{SEP_LINE}</b>\n"
            f"<b>• Sent: {sent_ok}</b>\n"
            f"<b>• Failed: {failed_cnt}</b>\n"
            f"<b>• Cleaned blocked/deleted users: {len(dead_users)}</b>",
            kb_bc,
        )
        return

    if ap_step == "ap_fl_name":
        if not text:
            await message.reply_text("<b>⚠️ Button name cannot be empty.</b>")
            return
        ap = read_admin_power_data()
        fl = ap.get("fl") if isinstance(ap.get("fl"), dict) else {}
        fl["n"] = text
        ap["fl"] = fl
        write_admin_power_data(ap)
        st["ap_step"] = None
        txt, kb = build_ap_filter_list_menu()
        await message.reply_text(
            f"<b>✅ Filter List button name saved: {html.escape(text)}</b>"
        )
        await message.reply_text(txt, reply_markup=kb)
        return

    if ap_step == "ap_fs_link":
        pending = st.get("ap_fs_pending") or {}
        cid = _parse_channel_id(pending.get("id"))
        cname = str(pending.get("n") or cid)
        if cid is None:
            st["ap_step"] = None
            st["ap_fs_pending"] = None
            return
        clink = ""
        if text.lower() != "skip":
            if not _is_url_target(text):
                await message.reply_text(
                    "<b>⚠️ Send a valid invite link (e.g. <code>https://t.me/+...</code>) or <code>skip</code>:</b>"
                )
                return
            clink = _normalize_url(text)
        ap = read_admin_power_data()
        fs = list(ap.get("fs") or [])
        fs = [c for c in fs if _parse_channel_id(c.get("id")) != cid]
        entry_fs: dict = {"id": cid, "n": cname}
        if clink:
            entry_fs["l"] = clink
        fs.append(entry_fs)
        ap["fs"] = fs
        write_admin_power_data(ap)
        st["ap_step"] = None
        st["ap_fs_pending"] = None
        txt, kb = build_ap_force_sub_menu()
        await message.reply_text(
            f"<b>✅ Channel saved: {html.escape(cname)} (<code>{cid}</code>)</b>"
        )
        await message.reply_text(txt, reply_markup=kb)
        return

    # ---------- /create_id awaiting ID Name ----------
    if st.get("creating_id"):
        if not text:
            await message.reply_text("<b>⚠️ Please send a valid ID Name.</b>")
            return
        st["creating_id"] = False
        slot = 2 if st.get("creating_id_slot") == 2 else 1
        target_ch = get_channel_id_for_slot(slot)
        new_uid, entry = create_channel_id_record(text, slot=slot)
        pin_status = ""
        if target_ch is not None:
            try:
                pin_msg = await client.send_message(
                    target_ch,
                    f"<code>{html.escape(entry['name'])}</code> [<code>{html.escape(new_uid)}</code>]",
                )
                await client.pin_chat_message(
                    target_ch, pin_msg.id, disable_notification=True
                )
                pin_status = f"\n<b>📌 Sent message to Channel {slot:02d} and pinned it.</b>"
            except Exception as e:
                pin_status = (
                    f"\n<b>⚠️ Failed to pin in Channel {slot:02d}: {html.escape(str(e))}</b>"
                )

        await message.reply_text(
            f"<b>✅ New ID created (Channel {slot:02d})!</b>\n"
            f"<b>🏷 Name: <code>{html.escape(entry['name'])}</code></b>\n"
            f"<b>🔑 ID: <code>{html.escape(new_uid)}</code></b>{pin_status}\n"
            f"<b>New messages arriving in Channel {slot:02d} will be saved under this ID.</b>",
            reply_markup=build_create_id_channel_kb(),
        )
        return

    # ---------- Filter edit inputs ----------
    if st.get("filter_edit_step") == "awaiting_filter_title":
        if not text:
            await message.reply_text("<b>⚠️ Title cannot be empty.</b>")
            return
        ok_b, err_b = _validate_bracket_codes_in_title(text)
        if not ok_b:
            await message.reply_text(
                f"<b>⚠️ Invalid title code! Not saved.</b>\n<b>Reason: {html.escape(err_b)}</b>"
            )
            return
        p_list = st.get("filter_edit_path") or []
        f_data = read_filter_data()
        root_list = f_data.get("b", [])
        node = get_node_by_path(root_list, p_list)
        if node is not None:
            node["title"] = text
            write_filter_data({"b": root_list})
            st["filter_edit_step"] = None
            st["filter_edit_path"] = None
            await message.reply_text(f"<b>✅ Title updated: {html.escape(text)}</b>")
        return

    if st.get("filter_edit_step") == "awaiting_filter_id":
        p_list = st.get("filter_edit_path") or []
        f_data = read_filter_data()
        root_list = f_data.get("b", [])
        node = get_node_by_path(root_list, p_list)
        if node is not None:
            if node.get("subs"):
                node.pop("id", None)
                node.pop("direct", None)
                write_filter_data({"b": root_list})
                st["filter_edit_step"] = None
                st["filter_edit_path"] = None
                await message.reply_text(
                    "<b>⚠️ This button has sub-buttons, so an ID/link cannot be saved on it.</b>"
                )
                return
            if not text or text.lower() == "none":
                node.pop("id", None)
                node.pop("direct", None)
                write_filter_data({"b": root_list})
                st["filter_edit_step"] = None
                st["filter_edit_path"] = None
                await message.reply_text("<b>✅ Linked ID/Link removed.</b>")
            else:
                cleaned_id, is_direct = _parse_id_spec(text)
                if not cleaned_id:
                    await message.reply_text(
                        "<b>⚠️ Please enter a valid ID or Link.</b>"
                    )
                    return
                node["id"] = cleaned_id
                if is_direct:
                    node["direct"] = True
                else:
                    node.pop("direct", None)
                write_filter_data({"b": root_list})
                st["filter_edit_step"] = None
                st["filter_edit_path"] = None
                await message.reply_text(
                    f"<b>✅ Linked ID/Link updated: {html.escape(cleaned_id)}</b>"
                )
        return

    if st.get("filter_edit_step") == "awaiting_filter_sub":
        p_list = st.get("filter_edit_path") or []
        f_data = read_filter_data()
        root_list = f_data.get("b", [])
        ok, msg_txt = add_sub_buttons_to_node(
            root_list, p_list, text, bot1_username=bot1_uname
        )
        if ok:
            write_filter_data({"b": root_list})
            st["filter_edit_step"] = None
            st["filter_edit_path"] = None
        await message.reply_text(msg_txt)
        return

    # ---------- Search Mode input ----------
    if st.get("search_mode") in ("view", "edit") and text:
        mode = st["search_mode"]
        st["search_mode"] = None
        st["last_search_query"] = text
        res_text, res_kb = render_search_results_page(text, page=0, mode=mode, jump=1)
        await message.reply_text(res_text, reply_markup=res_kb)
        return

    # ---------- Filter Mode ----------
    if st.get("filter_mode") and text:
        if text.lower().startswith("search ") or text.lower().startswith("search:"):
            q_str = re.sub(r"^search[:\s]+", "", text, flags=re.IGNORECASE).strip()
            if q_str:
                st["last_search_query"] = q_str
                res_text, res_kb = render_search_results_page(
                    q_str, page=0, mode="edit", jump=1
                )
                await message.reply_text(res_text, reply_markup=res_kb)
                return
        reply_msg = process_filter_input_line(text, bot1_username=bot1_uname)
        await message.reply_text(reply_msg)
        return

    # ---------- Delete mode ----------
    if st.get("delete_mode") and text:
        d_slot, d_rec, d = find_record_across_stores(text)
        recs = d.get("records", {})
        if d_slot is not None and d_rec is not None and text in recs:
            del recs[text]
            if d.get("active_id") == text:
                d["active_id"] = None
            write_json_data_for_slot(d, d_slot)
            await message.reply_text(f"<b>🗑 ID {html.escape(text)} (Channel {d_slot:02d}) deleted.</b>")
        else:
            await message.reply_text(f"<b>❌ ID {html.escape(text)} not found.</b>")
        return

    # ---------- /edit_id steps ----------
    if st.get("edit_step") == "awaiting_edit_id":
        fwd_c, fwd_m = _extract_forward_chat_and_msg_id(message)
        target = text
        found_slot, found_rec, d = find_record_across_stores(target)

        if found_rec is None:
            bracket_matches = re.findall(r"\[([A-Za-z0-9]+)\]", text or "")
            for cand in reversed(bracket_matches):
                cs, cr, cd = find_record_across_stores(cand)
                if cr is not None:
                    target = cand
                    found_slot, found_rec, d = cs, cr, cd
                    break

        if found_rec is None or found_slot is None:
            await message.reply_text(
                "<b>❌ ID not found. Send the Unique ID or forward the channel message (e.g. <code>King 01 [aaa0]</code>).</b>"
            )
            return

        fwd_cid = getattr(fwd_c, "id", None) if fwd_c else None
        if fwd_c and fwd_m and fwd_cid in (CHANNEL_ID, CHANNEL_ID_2):
            st["edit_forwarded_msg"] = message
        elif not (fwd_c or fwd_m):
            st["edit_forwarded_msg"] = None

        st["edit_id"] = target
        st["edit_page"] = 0
        st["edit_step"] = None
        page_text, kb = render_edit_page(target, 0, st.get("edit_jump", 1))
        await message.reply_text(page_text, reply_markup=kb)
        return

    if st.get("edit_step") == "awaiting_edit_forward_msg":
        uid = st.get("edit_id")
        fwd_c, fwd_m = _extract_forward_chat_and_msg_id(message)
        if fwd_c or fwd_m:
            st["edit_forwarded_msg"] = message
            st["edit_step"] = "awaiting_new_name"
            await message.reply_text(
                "<b>✅ Forwarded message received!</b>\n"
                "<b>✏️ Now send the new ID Name:</b>",
                reply_markup=InlineKeyboardMarkup(
                    [
                        [
                            InlineKeyboardButton(
                                "🎲 New Random ID", callback_data=f"e_rand_id|{uid}"
                            ),
                            InlineKeyboardButton(
                                "🔤 Custom ID", callback_data=f"e_custom_id|{uid}"
                            ),
                        ]
                    ]
                ),
            )
            return
        if text:
            st["edit_pending_new_name"] = text
            nf_slot, nf_rec, d = find_record_across_stores(uid or "")
            recs = d.get("records", {})
            if nf_slot is not None and nf_rec is not None and uid in recs:
                entry = _normalize_entry(uid, recs[uid])
                entry["name"] = text
                sync_ok, sync_info = await _sync_channel_pin_message(
                    client, uid, entry, st.get("edit_forwarded_msg")
                )
                recs[uid] = entry
                write_json_data_for_slot(d, nf_slot)
                st["edit_step"] = None
                st["edit_pending_new_name"] = None
                page_text, kb = render_edit_page(
                    uid, st.get("edit_page", 0), st.get("edit_jump", 1)
                )
                await message.reply_text(
                    f"<b>✅ Name updated: {html.escape(text)}</b>\n"
                    f"<b>📌 {html.escape(sync_info)}</b>",
                    reply_markup=InlineKeyboardMarkup(
                        [
                            [
                                InlineKeyboardButton(
                                    "🎲 New Random ID", callback_data=f"e_rand_id|{uid}"
                                ),
                                InlineKeyboardButton(
                                    "🔤 Custom ID", callback_data=f"e_custom_id|{uid}"
                                ),
                            ]
                        ]
                    ),
                )
                await message.reply_text(page_text, reply_markup=kb)
            return
        await message.reply_text(
            "<b>⚠️ Please forward the channel message or send the new ID Name.</b>"
        )
        return

    if st.get("edit_step") == "awaiting_new_name":
        if not text:
            await message.reply_text("<b>⚠️ New Name cannot be empty.</b>")
            return
        uid = st.get("edit_id")
        st["edit_pending_new_name"] = text
        nn_slot, nn_rec, d = find_record_across_stores(uid or "")
        recs = d.get("records", {})
        if nn_slot is not None and nn_rec is not None and uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            entry["name"] = text
            sync_ok, sync_info = await _sync_channel_pin_message(
                client, uid, entry, st.get("edit_forwarded_msg")
            )
            recs[uid] = entry
            write_json_data_for_slot(d, nn_slot)
            st["edit_step"] = None
            st["edit_forwarded_msg"] = None
            st["edit_pending_new_name"] = None
            page_text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await message.reply_text(
                f"<b>✅ Name updated: {html.escape(text)}</b>\n"
                f"<b>📌 {html.escape(sync_info)}</b>",
                reply_markup=InlineKeyboardMarkup(
                    [
                        [
                            InlineKeyboardButton(
                                "🎲 New Random ID", callback_data=f"e_rand_id|{uid}"
                            ),
                            InlineKeyboardButton(
                                "🔤 Custom ID", callback_data=f"e_custom_id|{uid}"
                            ),
                        ]
                    ]
                ),
            )
            await message.reply_text(page_text, reply_markup=kb)
        return

    if st.get("edit_step") == "awaiting_custom_alnum_id":
        uid = st.get("edit_id")
        c_slot, c_rec, d = find_record_across_stores(uid or "")
        if c_slot is None or c_rec is None:
            st["edit_step"] = None
            return
        candidate = text.strip()
        ok_fmt, err_msg = is_valid_custom_id_for_slot(candidate, c_slot)
        if not ok_fmt:
            await message.reply_text(f"<b>{html.escape(err_msg)}</b>")
            return
        recs = d.get("records", {})
        if candidate in recs and candidate != uid:
            await message.reply_text(
                f"<b>⚠️ ID <code>{html.escape(candidate)}</code> already exists! Send another ID:</b>"
            )
            return
        if uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            if st.get("edit_pending_new_name"):
                entry["name"] = st["edit_pending_new_name"]
            del recs[uid]
            recs[candidate] = entry
            if d.get("active_id") == uid:
                d["active_id"] = candidate
            sync_ok, sync_info = await _sync_channel_pin_message(
                client, candidate, entry, st.get("edit_forwarded_msg")
            )
            recs[candidate] = entry
            write_json_data_for_slot(d, c_slot)
            st["edit_id"] = candidate
            st["edit_step"] = None
            st["edit_forwarded_msg"] = None
            st["edit_pending_new_name"] = None
            page_text, kb = render_edit_page(
                candidate, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await message.reply_text(
                f"<b>✅ Custom ID saved: <code>{html.escape(candidate)}</code></b>\n"
                f"<b>📌 {html.escape(sync_info)}</b>"
            )
            await message.reply_text(page_text, reply_markup=kb)
        return

    if st.get("edit_step") == "awaiting_add_msg_ids":
        uid = st.get("edit_id")
        am_slot, am_rec, d = find_record_across_stores(uid or "")
        recs = d.get("records", {})
        if am_slot is not None and am_rec is not None and uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            ok, status_msg, updated_ids = apply_add_msg_ids_input(
                entry["message_ids"], text
            )
            if not ok:
                await message.reply_text(f"<b>{html.escape(status_msg)}</b>")
                return
            entry["message_ids"] = updated_ids
            recs[uid] = entry
            write_json_data_for_slot(d, am_slot)
            st["edit_step"] = None
            page_text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await message.reply_text(f"<b>{html.escape(status_msg)}</b>")
            await message.reply_text(page_text, reply_markup=kb)
        return

    if st.get("edit_step") == "awaiting_set_msg_order":
        uid = st.get("edit_id")
        so_slot, so_rec, d = find_record_across_stores(uid or "")
        recs = d.get("records", {})
        if so_slot is not None and so_rec is not None and uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            ok, status_msg, new_order = apply_set_msg_id_order(
                entry["message_ids"], text
            )
            if not ok:
                await message.reply_text(f"<b>{html.escape(status_msg)}</b>")
                return
            entry["message_ids"] = new_order
            recs[uid] = entry
            write_json_data_for_slot(d, so_slot)
            st["edit_step"] = None
            page_text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await message.reply_text(f"<b>{html.escape(status_msg)}</b>")
            await message.reply_text(page_text, reply_markup=kb)
        return

    if st.get("edit_step") == "awaiting_del_serials":
        uid = st.get("edit_id")
        ds_slot, ds_rec, d = find_record_across_stores(uid or "")
        recs = d.get("records", {})
        if ds_slot is not None and ds_rec is not None and uid in recs:
            entry = _normalize_entry(uid, recs[uid])
            mids = _clean_msg_ids_preserve_order(entry["message_ids"])
            serials = parse_serial_ranges(text, len(mids))
            if serials is None:
                await message.reply_text(
                    f"<b>⚠️ Enter serials between 1 and {len(mids)}, e.g.: 1-3, 5</b>"
                )
                return
            remove_set = {mids[s - 1] for s in serials}
            entry["message_ids"] = [m for m in mids if m not in remove_set]
            recs[uid] = entry
            write_json_data_for_slot(d, ds_slot)
            st["edit_step"] = None
            page_text, kb = render_edit_page(
                uid, st.get("edit_page", 0), st.get("edit_jump", 1)
            )
            await message.reply_text(f"<b>🗑 Removed serials {serials}.</b>")
            await message.reply_text(page_text, reply_markup=kb)
        return

    # ---------- Bot 1 Text -> Search only ----------
    if text:
        f_data = read_filter_data()
        if f_data.get("b"):
            st["last_search_query"] = text
            res_text, res_kb = render_search_results_page(text, page=0, mode="view", jump=1)
            sent_sr2 = await message.reply_text(res_text, reply_markup=res_kb)
            _save_search_msg_ctx(sent_sr2, text)
            return
        await message.reply_text(
            f"<b>❌ No search results found for: {html.escape(text)}</b>"
        )
        return

    await message.reply_text(build_command_list_text())


# ============================================================
# Bot 2 Handlers (Forwarder Bot)
# ============================================================
if sender_app is not None:

    @sender_app.on_message(filters.service)
    async def sender_bot_service_handler(client: Client, message: Message) -> None:
        if message.chat:
            asyncio.create_task(
                _delete_after_delay(client, message.chat.id, message.id, 1.0)
            )

    @sender_app.on_callback_query(filters.regex(r"^fsub_chk$"))
    async def sender_bot_fsub_check_cb(client: Client, cb: CallbackQuery) -> None:
        user_id = cb.from_user.id if cb.from_user else None
        if not user_id:
            await safe_answer(cb)
            return
        if ap_is_banned(user_id):
            await safe_answer(cb, "🚫 You are banned from using this bot.", alert=True)
            return
        unjoined = await get_unjoined_force_sub_channels(client, user_id)
        if unjoined:
            await safe_answer(cb, "⚠️ Please join all required channels first!", alert=True)
            if cb.message:
                await send_force_sub_prompt(
                    client, cb.message.chat.id, unjoined, is_edit=True, msg_obj=cb.message
                )
            return
        await safe_answer(cb, "✅ Joined! You can now use Bot 2.", alert=True)
        b2_st = get_state(user_id)
        pending_b2 = b2_st.pop("pending_fsub_payload", None)
        if cb.message:
            if pending_b2:
                if pending_b2.isdigit() and 1 <= len(pending_b2) <= 20:
                    temp_entry, status = resolve_temp_link_for_user(pending_b2, user_id)
                    if status == "ok" and temp_entry:
                        resolved_uid = (
                            temp_entry.user_id_overrides.get(user_id)
                            or temp_entry.real_unique_id
                        )
                        await forward_channel_messages_by_id(
                            client,
                            user_id,
                            cb.message,
                            resolved_uid,
                            target_msg_ids=temp_entry.custom_msg_ids,
                            custom_label=temp_entry.custom_label,
                        )
                        return
                elif is_authorized(user_id):
                    await forward_channel_messages_by_id(client, user_id, cb.message, pending_b2)
                    return
            await safe_edit_message(
                cb.message,
                f"<b>✅ Verified! Bot 2 is ready.</b>\n<b>{SEP_LINE}</b>\n"
                "<b>Open your link again to receive files.</b>",
            )

    @sender_app.on_message(filters.private & ~filters.service)
    async def sender_bot_message_handler(client: Client, message: Message) -> None:
        user_id = message.from_user.id if message.from_user else None
        if not user_id:
            return

        if ap_is_banned(user_id):
            await message.reply_text("<b>🚫 You are banned from using this bot.</b>")
            return

        raw_early_b2 = clean_text_input(message.text or message.caption or "")
        b2_payload = raw_early_b2
        if raw_early_b2.lower().startswith("/start"):
            b2_parts = raw_early_b2.split(maxsplit=1)
            b2_payload = clean_text_input(b2_parts[1]) if len(b2_parts) == 2 else ""
        unjoined_s2 = await get_unjoined_force_sub_channels(client, user_id)
        if unjoined_s2:
            await send_force_sub_prompt(
                client,
                message.chat.id,
                unjoined_s2,
                payload=b2_payload or None,
                user_id=user_id,
            )
            return

        allowed = is_authorized(user_id)
        raw_txt = clean_text_input(message.text or message.caption or "")

        if raw_txt.lower().startswith("/start"):
            parts = raw_txt.split(maxsplit=1)
            payload = clean_text_input(parts[1]) if len(parts) == 2 else ""
            if not payload:
                if not allowed:
                    await send_non_allowed_user_log(
                        client,
                        message.from_user,
                        "Bot 2 /start",
                        "Opened Bot 2 without payload",
                    )
                await message.reply_text(
                    f"<b>📥 Bot 2 Ready</b>\n<b>{SEP_LINE}</b>\n"
                    "<b>Use a temporary link to receive channel messages.</b>"
                )
                return

            if payload.isdigit() and 1 <= len(payload) <= 20:
                temp_entry, status = resolve_temp_link_for_user(payload, user_id)
                if status == "forbidden":
                    if not allowed:
                        await send_non_allowed_user_log(
                            client,
                            message.from_user,
                            "Bot 2 Temp Link Forbidden",
                            f"Temp ID: {payload}",
                        )
                    await message.reply_text(
                        "<b>⛔ This link can only be used by the user who created it!</b>"
                    )
                    return
                if status == "expired" or not temp_entry:
                    if not allowed:
                        await send_non_allowed_user_log(
                            client,
                            message.from_user,
                            "Bot 2 Temp Link Expired",
                            f"Temp ID: {payload}",
                        )
                    await message.reply_text(
                        "<b>⏳ This link has expired (1 minute) or was revoked!</b>\n"
                        "<b>Click the button again to generate a new link.</b>"
                    )
                    return
                resolved_uid = (
                    temp_entry.user_id_overrides.get(user_id)
                    or temp_entry.real_unique_id
                )
                if not allowed:
                    await send_non_allowed_user_log(
                        client,
                        message.from_user,
                        "Bot 2 Accessed Files via Time Link",
                        f"Label: {temp_entry.custom_label or resolved_uid} | ID: {resolved_uid}",
                    )
                await forward_channel_messages_by_id(
                    client,
                    user_id,
                    message,
                    resolved_uid,
                    target_msg_ids=temp_entry.custom_msg_ids,
                    custom_label=temp_entry.custom_label,
                )
                return

            if not allowed:
                await send_non_allowed_user_log(
                    client,
                    message.from_user,
                    "Bot 2 Blocked Direct ID",
                    f"Attempted payload: {payload}",
                )
                return

            await forward_channel_messages_by_id(client, user_id, message, payload)
            return

        if not allowed:
            if raw_txt:
                await send_non_allowed_user_log(
                    client,
                    message.from_user,
                    "Bot 2 Blocked Direct Text/ID",
                    f"Sent: {raw_txt}",
                )
            return

        target_id = raw_txt
        if not target_id:
            await message.reply_text(
                f"<b>📥 Bot 2 Ready</b>\n<b>{SEP_LINE}</b>\n"
                "<b>Send a Unique ID to forward channel messages.</b>"
            )
            return

        if target_id.isdigit() and 1 <= len(target_id) <= 20:
            temp_entry, status = resolve_temp_link_for_user(target_id, user_id)
            if status == "forbidden":
                await message.reply_text(
                    "<b>⛔ This link/ID can only be used by the user who created it!</b>"
                )
                return
            if status == "expired" or not temp_entry:
                await message.reply_text(
                    "<b>⏳ This ID has expired (1 minute) or was revoked!</b>\n"
                    "<b>Click the button again to generate a new ID.</b>"
                )
                return
            resolved_uid = (
                temp_entry.user_id_overrides.get(user_id)
                or temp_entry.real_unique_id
            )
            await forward_channel_messages_by_id(
                client,
                user_id,
                message,
                resolved_uid,
                target_msg_ids=temp_entry.custom_msg_ids,
                custom_label=temp_entry.custom_label,
            )
            return

        await forward_channel_messages_by_id(client, user_id, message, target_id)


async def run_all_bots() -> None:
    global ADMIN_WATCH_TASK
    await app.start()
    await ensure_bot_username(app)
    if sender_app is not None:
        await sender_app.start()
        await ensure_bot_username(sender_app)

    start_env_web_and_ping_services()
    await _restore_pyrogram_peers_from_mongo(app, "bot1_peers")
    if sender_app is not None:
        await _restore_pyrogram_peers_from_mongo(sender_app, "bot2_peers")
    await warmup_all_peers(app, sender_app)
    _save_pyrogram_peers_to_mongo(app, "bot1_peers")
    if sender_app is not None:
        _save_pyrogram_peers_to_mongo(sender_app, "bot2_peers")

    is_adm, adm_msg = await check_channel_is_admin(app)
    await notify_allowed_users(app, adm_msg)

    if USE_LOCAL_JSON_DATA and not MONGO_CONNECTED and MONGO_CONNECT_ERROR:
        await notify_allowed_users(
            app,
            f"<b>⚠️ MongoDB connect হয়নি!</b>\n"
            f"<b>• Reason: {html.escape(MONGO_CONNECT_ERROR)}</b>\n"
            "<b>• Bot is currently running on Local JSON data.</b>",
        )

    if AP_SYNC_CONFLICT is not None:
        conflict_kb = InlineKeyboardMarkup(
            [
                [
                    InlineKeyboardButton(
                        "📁 Use Local Data", callback_data="sync_ap|local"
                    ),
                    InlineKeyboardButton(
                        "☁️ Use MongoDB Data", callback_data="sync_ap|mongo"
                    ),
                ]
            ]
        )
        for a_uid in sorted(ALLOWED_USERS):
            try:
                await app.send_message(
                    a_uid,
                    "<b>⚠️ Admin Power data mismatch detected!</b>\n"
                    f"<b>{SEP_LINE}</b>\n"
                    "<b>Local JSON and MongoDB Atlas have different Admin Power settings.</b>\n"
                    "<b>Which one do you want to keep? (Both will be updated with your choice.)</b>",
                    reply_markup=conflict_kb,
                )
            except Exception:
                pass

    ADMIN_WATCH_TASK = asyncio.create_task(_watch_channel_admin_loop(app))

    logger.info(
        "Bot 1 (Channel Monitor/Search/Filter) & Bot 2 (Forwarder) are running..."
    )
    try:
        while True:
            await asyncio.sleep(3600)
    finally:
        if ADMIN_WATCH_TASK is not None:
            ADMIN_WATCH_TASK.cancel()
        if sender_app is not None:
            try:
                await sender_app.stop()
            except Exception:
                pass
        try:
            await app.stop()
        except Exception:
            pass


if __name__ == "__main__":
    logger.info("Starting Pyrogram Channel-Backed Dual Bot...")
    app.run(run_all_bots())
