# TA-HD-Anime-Search-Bot

# TA Dual-Bot Telegram File Share & Filter Manager (`m8.py`)

A dual-bot Pyrogram Telegram system with:

* **Bot 1 (Control / Search / Filter / Group Search Bot)**: Manages IDs, hierarchical filter buttons, `/admin_power` settings, force-sub checks, user bans, broadcasts, and connected group search.
* **Bot 2 (Private Copy / Delivery Bot)**: Delivers channel files using `copy_message` (no forward tag, keeping storage channels private) via 1-minute user-locked temporary links.
* **Dual Storage Channels**: `CHANNEL_ID` (`data_store.json`) and `CHANNEL_ID_2` (`data_store_2.json`).
* **Optional MongoDB Atlas Sync + Render/Koyeb ENV Mode** with built-in Flask keep-alive server and self-ping service.

---

## Requirements

Install dependencies:

```bash
pip install -r requirements.txt
```

Packages included in `requirements.txt`:

* `pyrogram`
* `tgcrypto`
* `pymongo`
* `dnspython`
* `flask`
* `requests`

---

## Top-Level Configuration Switches (`m8.py`)

At the top of `m8.py`:

```python
USE_LOCAL_JSON_DATA = True       # True = Local JSON ON (MongoDB optional), False = MongoDB required
USE_CONFIG_JSON_MODE = True      # True = config.json setup, False = ENV + Flask + Ping mode
COLLECTION_NAME = "bot_data_store"
```

* **`USE_LOCAL_JSON_DATA = True`**: Uses local JSON files (`data_store.json`, `data_store_2.json`, `filter_data.json`, `admin_power.json`, `users_data.json`). If MongoDB is configured and connected, data mirrors and merges non-destructively between local JSON and MongoDB. If MongoDB fails to connect, the bot still runs and notifies allowed users.
* **`USE_LOCAL_JSON_DATA = False`**: Local JSON files are disabled. MongoDB connection is required for the bot to start.
* **`USE_CONFIG_JSON_MODE = True`**: Prompts only for missing fields and saves them to `config.json` (never uploaded to MongoDB). Flask and ping service remain disabled.
* **`USE_CONFIG_JSON_MODE = False`**: Reads all settings from environment variables and starts the Flask web server + `RENDER_EXTERNAL_HOSTNAME` ping service (every 600s).

---

## Setup Guide

### Option A: Local / VPS Setup (`USE_CONFIG_JSON_MODE = True`)

1. Set `USE_CONFIG_JSON_MODE = True` in `m8.py`.
2. Run:

   ```bash
   python3 m8.py
   ```
3. On first run, enter only the missing values:
   * `BOT_TOKEN` (Bot 1 — Control / Search / Filter Bot)
   * `BOT_TOKEN_2` (Bot 2 — File Delivery Bot)
   * `CHANNEL_ID` (Private Storage Channel 01, e.g. `-1001234567890`)
   * `CHANNEL_ID_2` (Optional Private Storage Channel 02 for `data_store_2.json`)
   * `LOG_CHANNEL_ID` (Optional Log Channel — also required for Global Files Up/Down)
   * `API_ID` & `API_HASH` (press Enter for defaults)
   * `ALLOWED_USERS` (comma-separated Telegram User IDs)
   * `MONGO_URI` & `DB_NAME` (optional when `USE_LOCAL_JSON_DATA = True`, required when `False`)
4. Make sure **both bots** are added as Administrators in:
   * `CHANNEL_ID` and `CHANNEL_ID_2` (with pin & post edit rights for Bot 1)
   * `LOG_CHANNEL_ID` (if used)
   * Any Force Sub channels (with invite link access)

### Option B: Render.com / Koyeb Deployment (`USE_CONFIG_JSON_MODE = False`)

1. Set `USE_CONFIG_JSON_MODE = False` in `m8.py`.
2. Set these Environment Variables on your hosting platform:

| Variable | Required | Description |
| --- | --- | --- |
| `BOT_TOKEN` | Yes | Bot 1 token (Control / Search / Filter / Group Bot) |
| `BOT_TOKEN_2` | Yes | Bot 2 token (File Delivery Bot) |
| `CHANNEL_ID` | Yes | Storage Channel 01 ID (e.g. `-1001234567890`) |
| `CHANNEL_ID_2` | No | Storage Channel 02 ID (`data_store_2.json`) |
| `LOG_CHANNEL_ID` | No | Log Channel ID for non-admin logs & Global Files |
| `API_ID` | No | Telegram API ID (defaults to `6`) |
| `API_HASH` | No | Telegram API Hash |
| `ALLOWED_USERS` | Yes | Comma-separated admin User IDs |
| `MONGO_URI` | If local OFF | MongoDB Atlas connection string |
| `DB_NAME` | If local OFF | MongoDB database name |
| `RENDER_EXTERNAL_HOSTNAME` | No | Auto-set by Render for keep-alive ping every 600s |
| `PORT` | No | Web server port (defaults to `8080`) |

3. Start command:

   ```bash
   python3 m8.py
   ```

---

## Dual-Channel ID Routing Rules

* **Channel 01 (`data_store.json`)**: Auto-generated and custom IDs **must start with a letter** (not a number) and contain at least one digit, e.g. `aaa1`, `Ab12`.
* **Channel 02 (`data_store_2.json`)**: Auto-generated and custom IDs **must start with `2`** and include letters after it, e.g. `2aaa`, `2Ab1`.
* Bot 1 & Bot 2 automatically detect which channel and JSON store to use from the ID prefix (or from the forwarded message's channel during `/edit_id`).
* Pinned channel messages are formatted in **mono style** (`<code>Name</code> [<code>ID</code>]`) for one-tap copying.
* Bot 2 sends files using **`copy_message`** (no forward tag, keeping storage channels private).
* Missing/deleted channel message IDs are automatically removed from the record when opened.

---

## Bot Commands (Allowed Users)

| Command | Description |
| --- | --- |
| `/start` | Opens start message (if configured) and/or filter button list |
| `/commands` | Displays command list |
| `/create_id` | Toggles Create ID mode with `Channel 01` and `Channel 02` buttons (repeats buttons after each creation) |
| `/edit_id` | Edit an ID by typing the Unique ID or forwarding its pinned channel message (`King 01 [aaa1]`). Supports renaming, changing ID (Random/Custom), adding/reordering/removing message IDs, setting active ID, clearing messages, or deleting the ID |
| `/delete` | Toggles Delete mode (send a Unique ID to delete it) |
| `/filter` | Toggles Filter builder/editor mode |
| `/admin_power` | Toggles the Admin Power control panel |

---

## Filter Syntax (`/filter` Mode)

* Single buttons (one per item): `button 01 / button 02 / button 03`
* Linked to ID or URL: `button 01 = [id_or_link]`
* Direct send (skips Quality/Episode menu): `button 01 = [id_or_link]=`
* Nested sub-buttons: `button 01 > sub 1 = id / sub 2 = id`
* Bracket codes:
  * `[l]` — Categorize sub-buttons alphabetically (A–Z, Number, Special) and hide from search
  * `[s]` — Hide button from search
  * `[i]` — Always generate a filter UID link
  * Combined codes: `[i,l,s]`, `[i,s,l]`, `[s,i]`
* Search inside filter mode: `search <name>`

---

## `/admin_power` Features (Stored in compressed `admin_power.json`)

* **Start Message**: Add/View/Delete bold start message, `Send to Allowed` ON/OFF toggle (default OFF), Add buttons (`/` = new row, `//` = same row), View/Delete saved buttons.
* **Global Files**: Save Up / Save Down from `LOG_CHANNEL_ID`, Edit Up / Edit Down (Add/Change/Delete Media & Caption), Delete Up / Delete Down. Sent directly via `copy_message` (not forwarded) around the ID's files.
* **Restrict**: Global `protect_content` ON/OFF (default ON).
* **Ban / Unban**: Ban or unban one or multiple comma-separated User IDs across both bots.
* **Auto Delete**: Quick presets (`15m`, `30m`, `1h`, `1d`, `7d`, `OFF`) or custom durations (`3m`, `1h3m`, `5s`). Included as a notice inside Bot 2's opening message.
* **Allow User Overrides** (all default ON):
  * `Restrict Bypass`
  * `Auto Delete Bypass`
  * `ID Open Message Hide`
  * `Global Files Hide`
* **Force Sub Change**: Forward channel messages to add required channels (auto-fetches invite link if possible, otherwise prompts), View/Delete channels. Applies to both regular and allowed users on both bots, and preserves deep-link payloads after `Check Joined`.
* **Filter List**: Toggle hiding the filter list on `/start` (appending `View All List` to the start message), customize or delete the button name.
* **Broadcast**: Sends any text/media announcement to all users stored in compressed `users_data.json` (skipping banned users and cleaning blocked/deleted users).
* **Group Detail**:
  * Auto-notifies allowed users with `Connect` / `Delete` / `Block` buttons whenever Bot 1 is made admin in a group.
  * Add Group (via forwarded message), Group List (view full group & admin/owner details, delete, block), Block Group List (view details, unblock, connect).
  * Inside connected groups, **only Bot 1** responds: every message (including `/start` and other commands) is treated as a search query, silent when no match is found, attaches the `View All List` button linking to Bot 1 PM, and blocks filter ID links inside groups.
