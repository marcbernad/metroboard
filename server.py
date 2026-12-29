from datetime import datetime, timezone
import os
import re
import threading
import time
import unicodedata
from flask import Flask, Response, jsonify, request
from flask_cors import CORS
import requests

app = Flask(__name__)
CORS(app)  # Autorise le navigateur / simulateur à lire votre JSON

API_KEY = os.environ.get("PRIM_API_KEY")
PRIM_URL = "https://prim.iledefrance-mobilites.fr/marketplace/requete-ligne"
LINE_REF = "STIF:Line::C01380:"

# Budget quota (1500/jour max gratuit sur PRIM)
CACHE_TTL_SECONDS = 60
RATE_LIMIT_BACKOFF_SECONDS = 300
MAX_STALE_SECONDS = 600
IDLE_PAUSE_SECONDS = 300
DAILY_SOFT_CAP = 1400

HOLD_SECONDS = 6.0
MEMORY_TTL_SECONDS = 60.0

# Fenêtre d'affichage (en minutes) autour de l'heure estimée sur calls[0]
DELTA_MIN = -0.35
DELTA_MAX = 6.0

# Garde-fou terminus : évite d'afficher une rame "collée" au bout avant son départ effectif
TERMINUS_DEPART_MAX_DELTA = 1.5

_last_fetch_ts = 0.0
_last_success_ts = 0.0
_last_client_ts = 0.0
_backoff_until_ts = 0.0
_quota_day_key = ""
_quota_calls_today = 0

_cached_payload = {
    "trains": [],
    "live_count": 0,
    "ok": False,
    "cache_age_seconds": None,
}
_last_diag = {
    "brutes": 0,
    "candidats": 0,
    "filtre_delta": 0,
    "terminus_ignores": 0,
    "ecrasees_dedup": 0,
    "hold_actives": 0,
    "final": 0,
}

_fetch_lock = threading.Lock()
_fetch_in_progress = False

_http_session = requests.Session()

# Ordre exact de tes 23 LEDs (index 0 à 22)
STATIONS_ORDERED = [
    "Gare d'Austerlitz",              # 0
    "Jussieu",                        # 1
    "Cardinal Lemoine",               # 2
    "Maubert - Mutualité",            # 3
    "Cluny - La Sorbonne",            # 4
    "Odéon",                          # 5
    "Mabillon",                       # 6
    "Sèvres - Babylone",              # 7
    "Vaneau",                         # 8
    "Duroc",                          # 9
    "Ségur",                          # 10
    "La Motte-Picquet - Grenelle",    # 11
    "Avenue Émile Zola",              # 12
    "Charles Michels",                # 13
    "Javel - André Citroën",          # 14
    "Église d'Auteuil",               # 15
    "Michel-Ange - Auteuil",          # 16
    "Porte d'Auteuil",                # 17
    "Boulogne - Jean Jaurès",         # 18
    "Boulogne - Pont de Saint-Cloud", # 19
    "Michel-Ange - Molitor",          # 20
    "Chardon-Lagache",                # 21
    "Mirabeau",                       # 22
]

# Parcours réel des rames dans chaque sens (avec la boucle d'Auteuil)
ROUTE_BOULOGNE = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
ROUTE_AUSTERLITZ = [19, 18, 20, 21, 22, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]


def normalize_name(text: str) -> str:
    if not text:
        return ""
    text = unicodedata.normalize("NFD", text)
    text = "".join(ch for ch in text if unicodedata.category(ch) != "Mn")
    text = text.lower()
    text = re.sub(r"[^a-z0-9]+", " ", text).strip()
    return text


STATION_INDEX_BY_NORM = {
    normalize_name(name): idx for idx, name in enumerate(STATIONS_ORDERED)
}

ALIASES_TO_INDEX = {
    normalize_name("Boulogne Pont de Saint-Cloud"): 19,
    normalize_name("Boulogne Pont de St Cloud"): 19,
    normalize_name("Avenue Emile Zola"): 12,
    normalize_name("Emile Zola"): 12,
    normalize_name("Eglise d'Auteuil"): 15,
    normalize_name("Eglise d Auteuil"): 15,
    normalize_name("La Motte Picquet Grenelle"): 11,
    normalize_name("Cardinal-Lemoine"): 2,
    normalize_name("Michel-Ange-Molitor"): 20,
    normalize_name("Michel-Ange-Auteuil"): 16,
    normalize_name("Javel-Andre-Citroen"): 14,
}


def resolve_station_index(raw_name: str):
    norm = normalize_name(raw_name)
    if norm in STATION_INDEX_BY_NORM:
        return STATION_INDEX_BY_NORM[norm]
    if norm in ALIASES_TO_INDEX:
        return ALIASES_TO_INDEX[norm]
    for known_norm, idx in STATION_INDEX_BY_NORM.items():
        if known_norm and (known_norm in norm or norm in known_norm):
            return idx
    return None


def parse_iso_datetime(dt_str: str):
    if not dt_str:
        return None
    try:
        return datetime.fromisoformat(dt_str.replace("Z", "+00:00"))
    except Exception:
        return None


def get_prev_and_next_on_route(station_idx: int, direction: str):
    route = ROUTE_BOULOGNE if direction == "BOULOGNE" else ROUTE_AUSTERLITZ

    if station_idx not in route:
        return station_idx, station_idx

    pos = route.index(station_idx)
    prev_idx = route[pos - 1] if pos > 0 else route[0]
    next_idx = route[pos + 1] if pos < len(route) - 1 else route[-1]

    if direction == "AUSTERLITZ" and station_idx == 22:
        prev_idx = 21
        next_idx = 14

    return prev_idx, next_idx


_last_seen_idx = {
    "BOULOGNE": {},
    "AUSTERLITZ": {},
}

_last_route_pos = {
    "BOULOGNE": {},
    "AUSTERLITZ": {},
}


def _is_loop_zone(idx: int) -> bool:
    return idx in (14, 15, 16, 17, 18, 19, 20, 21, 22)


_prev_trains_by_key = {}
_train_memory = {}
_train_ids_by_key = {}
_next_train_id = 1


def _extract_journey_key(journey: dict, direction: str, next_idx: int) -> str:
    dvj = journey.get("DatedVehicleJourneyRef")
    if isinstance(dvj, dict):
        dvj = dvj.get("value")
    if isinstance(dvj, str) and dvj.strip():
        return dvj.strip()

    fvj = journey.get("FramedVehicleJourneyRef")
    if isinstance(fvj, dict):
        ref = fvj.get("DatedVehicleJourneyRef")
        if isinstance(ref, dict):
            ref = ref.get("value")
        if isinstance(ref, str) and ref.strip():
            return ref.strip()

    return f"{direction}:{next_idx}"


def _get_stable_train_id(key: tuple) -> int:
    global _next_train_id
    if key not in _train_ids_by_key:
        _train_ids_by_key[key] = _next_train_id
        _next_train_id += 1
    return _train_ids_by_key[key]


def _sync_quota_day():
    global _quota_day_key, _quota_calls_today
    day_key = datetime.now(timezone.utc).strftime("%Y-%m-%d")
    if day_key != _quota_day_key:
        _quota_day_key = day_key
        _quota_calls_today = 0


def fetch_live_ligne10():
    global _last_seen_idx, _last_route_pos, _prev_trains_by_key, _train_memory, _last_diag, _backoff_until_ts, _quota_calls_today

    if not API_KEY:
        print("[PRIM] PRIM_API_KEY manquante dans l'environnement.", flush=True)
        return None

    with _fetch_lock:
        _sync_quota_day()
        if _quota_calls_today >= DAILY_SOFT_CAP:
            print(f"[PRIM] Soft cap journalier atteint ({_quota_calls_today}/{DAILY_SOFT_CAP}).", flush=True)
            return None
        _quota_calls_today += 1

    headers = {
        "apikey": API_KEY,
        "Accept": "application/json",
        "User-Agent": "Metroboard-L10/2.19",
    }

    t0 = time.time()
    resp = _http_session.get(
        PRIM_URL,
        headers=headers,
        params={"LineRef": LINE_REF},
        timeout=12,
    )
    elapsed = time.time() - t0

    if resp.status_code == 429:
        _backoff_until_ts = time.time() + RATE_LIMIT_BACKOFF_SECONDS
        print(
            f"[PRIM] HTTP 429 en {elapsed:.2f}s : backoff {RATE_LIMIT_BACKOFF_SECONDS}s activé.",
            flush=True,
        )
        return None

    if resp.status_code != 200:
        print(f"[PRIM] HTTP {resp.status_code} en {elapsed:.2f}s : {resp.text[:200]}", flush=True)
        return None

    data = resp.json()
    service_delivery = data.get("Siri", {}).get("ServiceDelivery", {})
    resp_dt = parse_iso_datetime(service_delivery.get("ResponseTimestamp", ""))
    deliveries = service_delivery.get("EstimatedTimetableDelivery", [])

    journeys = []
    recorded_ages = []
    now = datetime.now(timezone.utc)
    for delivery in deliveries:
        for frame in delivery.get("EstimatedJourneyVersionFrame", []):
            for j in frame.get("EstimatedVehicleJourney", []):
                journeys.append(j)
                rec_dt = parse_iso_datetime(j.get("RecordedAtTime", ""))
                if rec_dt is not None:
                    recorded_ages.append(max(0.0, (now - rec_dt).total_seconds()))

    prim_age_str = (
        f"min={min(recorded_ages):.0f}s max={max(recorded_ages):.0f}s"
        if recorded_ages else "n/a"
    )
    resp_age_str = (
        f"{(now - resp_dt).total_seconds():.1f}s" if resp_dt is not None else "n/a"
    )
    print(f"[PRIM] HTTP 200 en {elapsed:.2f}s | resp_age={resp_age_str} | recorded_age=({prim_age_str})", flush=True)

    now_ts = time.time()
    seen_this_cycle = set()
    candidates = []

    skipped_no_calls = 0
    skipped_direction = 0
    skipped_station = 0
    skipped_delta = 0
    skipped_terminus = 0
    dropped_dedup = 0
    kept_by_hold = 0
    expired_hold = 0

    for journey in journeys:
        calls = journey.get("EstimatedCalls", {}).get("EstimatedCall", [])
        if not calls:
            skipped_no_calls += 1
            continue

        dest_list = journey.get("DestinationName", []) or journey.get("DirectionName", [])
        destination = dest_list[0].get("value", "") if dest_list else ""
        dest_norm = normalize_name(destination)

        if "boulogne" in dest_norm or "saint cloud" in dest_norm:
            direction = "BOULOGNE"
        elif "austerlitz" in dest_norm:
            direction = "AUSTERLITZ"
        else:
            skipped_direction += 1
            continue

        first_call = calls[0]
        stop_list = first_call.get("StopPointName", [])
        stop_name = stop_list[0].get("value", "") if stop_list else ""
        next_idx = resolve_station_index(stop_name)
        if next_idx is None:
            skipped_station += 1
            print(f"[WARN] Station non reconnue : stop_name='{stop_name}' | dest='{destination}'", flush=True)
            continue

        at_stop = bool(first_call.get("VehicleAtStop", False))
        time_str = (
            first_call.get("ExpectedArrivalTime")
            or first_call.get("ExpectedDepartureTime")
        )
        expected_dt = parse_iso_datetime(time_str)

        if expected_dt is not None:
            delta_minutes = (expected_dt - now).total_seconds() / 60.0
        else:
            delta_minutes = 0.0 if at_stop else 99.0

        if not at_stop and not (DELTA_MIN <= delta_minutes <= DELTA_MAX):
            skipped_delta += 1
            continue

        if not at_stop and next_idx in (0, 19) and delta_minutes > TERMINUS_DEPART_MAX_DELTA:
            skipped_terminus += 1
            continue

        prev_idx, _ = get_prev_and_next_on_route(next_idx, direction)

        if at_stop:
            station_idx = next_idx
            target_idx = next_idx
            state = "STOPPED"
        else:
            station_idx = prev_idx
            target_idx = next_idx
            state = "MOVING"

        journey_key = _extract_journey_key(journey, direction, next_idx)
        key = (direction, journey_key)

        route = ROUTE_BOULOGNE if direction == "BOULOGNE" else ROUTE_AUSTERLITZ
        if target_idx in route:
            cur_pos = route.index(target_idx)
            prev_pos = _last_route_pos[direction].get(journey_key)

            if prev_pos is not None:
                if cur_pos > prev_pos + 2:
                    clamped_pos = prev_pos + 2
                    target_idx = route[clamped_pos]
                    station_idx = route[max(0, clamped_pos - 1)]
                    _last_route_pos[direction][journey_key] = clamped_pos
                elif cur_pos < prev_pos:
                    target_idx = route[prev_pos]
                    station_idx = route[max(0, prev_pos - 1)]
                    state = "STOPPED"
                else:
                    _last_route_pos[direction][journey_key] = cur_pos
            else:
                _last_route_pos[direction][journey_key] = cur_pos

        prev_seen = _last_seen_idx[direction].get(journey_key)
        if prev_seen is not None and not _is_loop_zone(station_idx) and not _is_loop_zone(prev_seen):
            if direction == "AUSTERLITZ" and station_idx > prev_seen:
                station_idx = prev_seen
                target_idx = prev_seen
                state = "STOPPED"
            elif direction == "BOULOGNE" and station_idx < prev_seen:
                station_idx = prev_seen
                target_idx = prev_seen
                state = "STOPPED"
        _last_seen_idx[direction][journey_key] = station_idx

        if direction == "BOULOGNE" and station_idx == 19:
            target_idx = 19
            state = "STOPPED"

        if state == "STOPPED" or station_idx == target_idx:
            target_idx = station_idx
            state = "STOPPED"

        train_obj = {
            "id": _get_stable_train_id(key),
            "station_index": station_idx,
            "target_index": target_idx,
            "direction": direction,
            "state": state,
        }

        candidates.append((abs(delta_minutes), key, train_obj, stop_name, delta_minutes, at_stop))

    candidates.sort(key=lambda item: item[0])
    best_by_slot = {}
    for _, key, train, stop_name, delta_minutes, at_stop in candidates:
        slot = (train["direction"], train["station_index"])
        if slot not in best_by_slot:
            best_by_slot[slot] = (key, train, stop_name, delta_minutes, at_stop)
            seen_this_cycle.add(key)
            _train_memory[key] = {
                "train": train,
                "last_seen": now_ts,
                "stop_name": stop_name,
                "delta": delta_minutes,
            }
        else:
            dropped_dedup += 1

    expired_keys = []
    for key, entry in _train_memory.items():
        if key in seen_this_cycle:
            continue
        age = now_ts - entry["last_seen"]
        if HOLD_SECONDS > 0 and age <= HOLD_SECONDS:
            held_train = dict(entry["train"])
            held_train["state"] = "STOPPED"
            held_train["target_index"] = held_train["station_index"]
            slot = (held_train["direction"], held_train["station_index"])
            if slot not in best_by_slot:
                best_by_slot[slot] = (key, held_train, entry["stop_name"], entry["delta"], True)
                kept_by_hold += 1
        elif age > MEMORY_TTL_SECONDS:
            expired_keys.append(key)

    for key in expired_keys:
        del _train_memory[key]
        expired_hold += 1

    deduped = []
    for key, train, stop_name, delta_minutes, at_stop in best_by_slot.values():
        deduped.append(train)

    current_by_key = {}
    for _, train, stop_name, delta_minutes, _ in best_by_slot.values():
        diag_key = (train["direction"], train["station_index"])
        current_by_key[diag_key] = (train, stop_name, delta_minutes)
    _prev_trains_by_key = current_by_key

    _last_diag = {
        "brutes": len(journeys),
        "candidats": len(candidates),
        "filtre_delta": skipped_delta,
        "terminus_ignores": skipped_terminus,
        "ecrasees_dedup": dropped_dedup,
        "hold_actives": kept_by_hold,
        "final": len(deduped),
    }

    return {
        "trains": deduped,
        "live_count": len(deduped),
        "ok": True,
    }


def _background_refresh():
    global _last_success_ts, _cached_payload, _fetch_in_progress
    try:
        fresh = fetch_live_ligne10()
        if fresh is not None:
            with _fetch_lock:
                _cached_payload = fresh
                _last_success_ts = time.time()
    except Exception as exc:
        print(f"[PRIM] Exception : {exc}", flush=True)
    finally:
        with _fetch_lock:
            _fetch_in_progress = False


@app.route("/ligne10/status", methods=["GET"])
def get_ligne10_status():
    global _last_fetch_ts, _fetch_in_progress, _last_client_ts

    now_ts = time.time()
    with _fetch_lock:
        _sync_quota_day()
        client_active = (_last_client_ts == 0.0) or ((now_ts - _last_client_ts) <= IDLE_PAUSE_SECONDS)
        _last_client_ts = now_ts

        should_start = (
            client_active
            and not _fetch_in_progress
            and now_ts >= _backoff_until_ts
            and _quota_calls_today < DAILY_SOFT_CAP
            and (now_ts - _last_fetch_ts >= CACHE_TTL_SECONDS)
        )
        if should_start:
            _last_fetch_ts = now_ts
            _fetch_in_progress = True

    if should_start:
        threading.Thread(target=_background_refresh, daemon=True).start()

    with _fetch_lock:
        age = round(now_ts - _last_success_ts, 1) if _last_success_ts else None
        payload = dict(_cached_payload)
        payload["cache_age_seconds"] = age
        payload["server_timestamp"] = datetime.now(timezone.utc).isoformat()
        if age is None or age > MAX_STALE_SECONDS:
            payload["ok"] = False
        if request.args.get("debug") == "1":
            payload["diag"] = dict(_last_diag)
            payload["backoff_remaining_seconds"] = max(0, round(_backoff_until_ts - now_ts, 1))
            payload["quota_calls_today"] = _quota_calls_today
            payload["quota_soft_cap"] = DAILY_SOFT_CAP

    return jsonify(payload)


SIMU_HTML = """<!DOCTYPE html>
<html lang="fr">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Simulateur LED — Ligne 10</title>
  <style>
    :root { --bg:#0b0f17; --panel:#131a26; --panel-2:#1a2333; --text:#e5e7eb; --muted:#9ca3af; --accent:#38bdf8; --border:#263248; }
    * { box-sizing:border-box; }
    body { margin:0; font-family:-apple-system,BlinkMacSystemFont,"Segoe UI",Roboto,sans-serif; background:var(--bg); color:var(--text); padding:16px; }
    .wrap { max-width:1280px; margin:0 auto; display:grid; gap:14px; }
    .card { background:var(--panel); border:1px solid var(--border); border-radius:12px; padding:14px; }
    .row { display:flex; flex-wrap:wrap; gap:8px; align-items:center; margin-top:10px; }
    button { background:var(--panel-2); color:var(--text); border:1px solid var(--border); border-radius:8px; padding:7px 11px; cursor:pointer; font-size:0.84rem; }
    button.active { border-color:var(--accent); background:#0c2d42; color:#e0f2fe; }
    .strip { display:grid; grid-template-columns:repeat(23,minmax(0,1fr)); gap:5px; margin-top:12px; }
    .led-cell { background:#0e1420; border:1px solid var(--border); border-radius:8px; padding:6px 2px; text-align:center; cursor:pointer; }
    .bulb { width:18px; height:18px; border-radius:50%; margin:0 auto 4px; background:#111; }
    .idx { font-size:0.72rem; font-weight:700; }
    .name { font-size:0.58rem; color:var(--muted); white-space:nowrap; overflow:hidden; text-overflow:ellipsis; }
    .kpis { display:grid; grid-template-columns:repeat(4,1fr); gap:8px; margin-top:10px; }
    .kpi { background:var(--panel-2); border-radius:8px; padding:9px; }
    .grid-compare { display:grid; grid-template-columns:1fr; gap:14px; }
    pre#raw-json {
      background:#090d14; border:1px solid var(--border); border-radius:8px;
      padding:12px; font-size:0.8rem; line-height:1.38;
      min-height:360px; max-height:62vh; overflow:auto;
      white-space:pre-wrap; word-break:break-word; margin:8px 0 0;
    }
    pre#stream-log {
      background:#090d14; border:1px solid var(--border); border-radius:8px;
      padding:10px; font-size:0.78rem; line-height:1.4;
      max-height:180px; overflow:auto; margin:8px 0 0; color:#cbd5e1;
    }
    label.chk { display:flex; align-items:center; gap:6px; font-size:0.84rem; color:var(--muted); cursor:pointer; }
  </style>
</head>
<body>
  <div class="wrap">
    <div class="card">
      <h1 style="margin:0 0 4px;font-size:1.2rem;">Simulateur LED — Ligne 10 (vue vidéo JSON + LEDs)</h1>
      <div class="kpis">
        <div class="kpi"><div style="font-size:.72rem;color:#9ca3af;">Mode</div><div id="kpi-mode" style="font-weight:700;">realtime</div></div>
        <div class="kpi"><div style="font-size:.72rem;color:#9ca3af;">Rames</div><div id="kpi-count" style="font-weight:700;">0</div></div>
        <div class="kpi"><div style="font-size:.72rem;color:#9ca3af;">Croisements</div><div id="kpi-cross" style="font-weight:700;">0</div></div>
        <div class="kpi"><div style="font-size:.72rem;color:#9ca3af;">Cache</div><div id="kpi-cache" style="font-weight:700;">—</div></div>
      </div>
      <div class="strip" id="strip"></div>
      <div class="row" id="mode-buttons">
        <button data-mode="realtime" class="active">Temps réel</button>
        <button data-mode="wave_boot">Vague démarrage</button>
        <button data-mode="wave">Vague continue</button>
        <button data-mode="chase">Chenillard</button>
        <button data-mode="breathe">Respiration</button>
        <button data-mode="pingpong">Ping-Pong</button>
        <button data-mode="off">Éteint</button>
      </div>
      <div class="row">
        <button id="src-api" class="active">API Render (15s)</button>
        <button id="src-sim">Simulation locale</button>
        <button id="btn-refresh">Actualiser</button>
        <button id="btn-pause">Pause flux</button>
        <button id="btn-copy">Copier JSON</button>
        <label class="chk"><input type="checkbox" id="autoscroll" checked /> Auto-scroll flux</label>
      </div>
      <div id="status-line" style="margin-top:8px;color:#9ca3af;font-size:.85rem;">En attente…</div>
    </div>

    <div class="grid-compare">
      <div class="card">
        <strong>Flux comparatif (dernier état + diffs)</strong>
        <pre id="stream-log"></pre>
      </div>
      <div class="card">
        <strong>JSON brut complet</strong>
        <pre id="raw-json">{}</pre>
      </div>
    </div>
  </div>
  <script>
    const NUM_LEDS = 23, ORANGE = [255,100,0], VIOLET = [148,0,211], CYAN = [0,210,255];
    const STATIONS = ["Austerlitz","Jussieu","Card. Lemoine","Maubert","Cluny","Odéon","Mabillon","Sèvres-Bab.","Vaneau","Duroc","Ségur","La Motte","Émile Zola","Ch. Michels","Javel","Ég. Auteuil","M.-A. Auteuil","Pte Auteuil","Jean Jaurès","Boulogne","M.-A. Molitor","Chardon","Mirabeau"];
    const ROUTE_BOULOGNE = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19];
    const ROUTE_AUSTERLITZ = [19,18,20,21,22,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0];
    let mode = "realtime", source = "api", paused = false, timer = null, smoothed = new Map(), lastSig = "";
    const strip = document.getElementById("strip"), bulbs = [];
    for (let i=0;i<NUM_LEDS;i++){ const c=document.createElement("div"); c.className="led-cell"; c.innerHTML=`<div class="bulb"></div><div class="idx">#${i}</div><div class="name">${STATIONS[i]}</div>`; strip.appendChild(c); bulbs.push(c.querySelector(".bulb")); }
    function syncSource(){
      document.getElementById("src-api").classList.toggle("active", source==="api");
      document.getElementById("src-sim").classList.toggle("active", source==="sim");
      if(timer){ clearInterval(timer); timer=null; }
      if(source==="api" && !paused){ fetchApi(); timer=setInterval(fetchApi, 15000); }
    }
    function appendStream(data){
      const trains = data.trains || [];
      const compact = trains.map(x => `${x.id}:${x.direction[0]}${x.station_index}->${x.target_index}(${x.state[0]})`).join(" ");
      const sig = `${data.ok}|${trains.length}|${compact}`;
      const stamp = new Date().toLocaleTimeString();
      const logEl = document.getElementById("stream-log");
      const mark = sig === lastSig ? "=" : "*";
      lastSig = sig;
      logEl.textContent += `${mark} ${stamp} ok=${data.ok} age=${data.cache_age_seconds ?? "?"}s n=${data.live_count ?? trains.length} q=${data.quota_calls_today ?? "?"}/${data.quota_soft_cap ?? "?"} | ${compact}\n`;
      if(document.getElementById("autoscroll").checked) logEl.scrollTop = logEl.scrollHeight;
    }
    async function fetchApi(){
      if(source!=="api" || paused) return;
      try{
        const res = await fetch("/ligne10/status?debug=1",{cache:"no-store"});
        const data = await res.json();
        document.getElementById("raw-json").textContent = JSON.stringify(data,null,2);
        document.getElementById("kpi-cache").textContent = data.cache_age_seconds!=null ? `${data.cache_age_seconds}s` : "—";
        const now = performance.now();
        for(const t of (data.trains||[])) smoothed.set(`${t.direction}:${t.id??t.station_index}`,{train:t,lastSeenMs:now});
        for(const [k,v] of smoothed.entries()) if(now-v.lastSeenMs>20000) smoothed.delete(k);
        appendStream(data);
        document.getElementById("status-line").textContent = `OK · ${data.live_count??0} rames · quota ${data.quota_calls_today??"?"}/${data.quota_soft_cap??"?"}`;
      }catch(e){ document.getElementById("status-line").textContent = `Erreur : ${e.message}`; }
    }
    document.querySelectorAll("#mode-buttons button").forEach(b=>b.onclick=()=>{ mode=b.dataset.mode; document.querySelectorAll("#mode-buttons button").forEach(x=>x.classList.toggle("active",x===b)); document.getElementById("kpi-mode").textContent=mode; });
    document.getElementById("src-api").onclick=()=>{ source="api"; syncSource(); };
    document.getElementById("src-sim").onclick=()=>{ source="sim"; syncSource(); };
    document.getElementById("btn-refresh").onclick=()=>fetchApi();
    document.getElementById("btn-pause").onclick=()=>{ paused=!paused; document.getElementById("btn-pause").classList.toggle("active",paused); document.getElementById("btn-pause").textContent=paused?"Reprendre flux":"Pause flux"; if(!paused) syncSource(); };
    document.getElementById("btn-copy").onclick=()=>navigator.clipboard?.writeText(document.getElementById("raw-json").textContent);
    const scale=(rgb,k)=>[Math.round(rgb[0]*k),Math.round(rgb[1]*k),Math.round(rgb[2]*k)];
    function render(nowMs){
      const t = nowMs/1000, frame = Array.from({length:NUM_LEDS},()=>[0,0,0]);
      let crossings = 0;
      if(mode==="wave_boot"){ const path=[...ROUTE_BOULOGNE,...ROUTE_AUSTERLITZ.slice(1)]; const head=Math.floor(t*14)%path.length; for(let k=0;k<4;k++) frame[path[(head-k+path.length)%path.length]]=scale(head<ROUTE_BOULOGNE.length?ORANGE:VIOLET,1-k*0.22); }
      else if(mode==="wave"){ for(let i=0;i<NUM_LEDS;i++){ const w=0.5+0.5*Math.sin(i*0.45-t*2.4); frame[i]=[Math.round(ORANGE[0]*w+VIOLET[0]*(1-w)),Math.round(ORANGE[1]*w+VIOLET[1]*(1-w)),Math.round(ORANGE[2]*w+VIOLET[2]*(1-w))]; } }
      else if(mode==="chase"){ const pos=Math.floor(t*9)%NUM_LEDS; for(let d=-2;d<=2;d++) frame[(pos+d+NUM_LEDS)%NUM_LEDS]=scale(CYAN,1-Math.abs(d)*0.35); }
      else if(mode==="breathe"){ const p=0.25+0.75*(0.5+0.5*Math.sin(t*2.0)); for(let i=0;i<NUM_LEDS;i++) frame[i]=scale(i%2===0?ORANGE:VIOLET,p); }
      else if(mode==="pingpong"){ const span=(NUM_LEDS-1)*2, raw=Math.floor(t*12)%span, pos=raw<NUM_LEDS?raw:span-raw; frame[pos]=raw<NUM_LEDS?ORANGE:VIOLET; }
      else if(mode==="realtime"){
        const slots = Array.from({length:NUM_LEDS},()=>({oStop:false,vStop:false,oMove:false,vMove:false}));
        let active=0;
        for(const [k,e] of smoothed.entries()){ if(nowMs-e.lastSeenMs>20000){smoothed.delete(k);continue;} const tr=e.train,idx=Number(tr.station_index),target=Number(tr.target_index??idx); if(Number.isNaN(idx)||idx<0||idx>=NUM_LEDS)continue; active++; const isO=tr.direction==="BOULOGNE"; if(tr.state==="STOPPED"){if(isO)slots[idx].oStop=true;else slots[idx].vStop=true;}else{const dest=(target>=0&&target<NUM_LEDS)?target:idx;if(isO)slots[dest].oMove=true;else slots[dest].vMove=true;} }
        const pulse=0.35+0.65*(0.5+0.5*Math.sin(t*5.0)), alt=Math.floor(t*2.5)%2===0;
        for(let i=0;i<NUM_LEDS;i++){ const s=slots[i],oAny=s.oStop||s.oMove,vAny=s.vStop||s.vMove; if(oAny&&vAny){crossings++;frame[i]=scale(alt?ORANGE:VIOLET,pulse);}else if(s.oStop)frame[i]=ORANGE;else if(s.vStop)frame[i]=VIOLET;else if(s.oMove)frame[i]=scale(ORANGE,pulse);else if(s.vMove)frame[i]=scale(VIOLET,pulse); }
        document.getElementById("kpi-count").textContent=String(active);
      }
      document.getElementById("kpi-cross").textContent=String(crossings);
      for(let i=0;i<NUM_LEDS;i++){ const [r,g,b]=frame[i]; bulbs[i].style.background=`rgb(${r},${g},${b})`; bulbs[i].style.boxShadow=(r+g+b)>20?`0 0 12px rgba(${r},${g},${b},0.85)`:"none"; }
      requestAnimationFrame(render);
    }
    syncSource(); requestAnimationFrame(render);
  </script>
</body>
</html>
"""


@app.route("/simu", methods=["GET"])
def simu_page():
    return Response(SIMU_HTML, mimetype="text/html; charset=utf-8")


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5001))
    app.run(host="0.0.0.0", port=port)
