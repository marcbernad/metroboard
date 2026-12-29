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

CACHE_TTL_SECONDS = 30
RATE_LIMIT_BACKOFF_SECONDS = 120
MAX_STALE_SECONDS = 300
HOLD_SECONDS = 6.0
MEMORY_TTL_SECONDS = 60.0

# Fenêtre d'affichage (en minutes) autour de l'heure estimée sur calls[0]
DELTA_MIN = -0.35
DELTA_MAX = 6.0

# Garde-fou terminus : évite d'afficher une rame "collée" au bout avant son départ effectif
TERMINUS_DEPART_MAX_DELTA = 1.5

_last_fetch_ts = 0.0
_last_success_ts = 0.0
_backoff_until_ts = 0.0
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


def fetch_live_ligne10():
    global _last_seen_idx, _last_route_pos, _prev_trains_by_key, _train_memory, _last_diag, _backoff_until_ts

    if not API_KEY:
        print("[PRIM] PRIM_API_KEY manquante dans l'environnement.", flush=True)
        return None

    headers = {
        "apikey": API_KEY,
        "Accept": "application/json",
        "User-Agent": "Metroboard-L10/2.17",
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
        short_key = key[1].split(":")[-1]
        print(
            f"  Rame #{train['id']:02d} [{train['direction']:10s}] {train['state']:7s} | "
            f"idx={train['station_index']} -> target={train['target_index']} "
            f"[prochain={stop_name}, dans {delta_minutes:.1f} min, at_stop={at_stop}, key={short_key}]",
            flush=True,
        )

    current_by_key = {}
    for _, train, stop_name, delta_minutes, _ in best_by_slot.values():
        diag_key = (train["direction"], train["station_index"])
        current_by_key[diag_key] = (train, stop_name, delta_minutes)

    for diag_key, (old_train, old_stop, old_delta) in _prev_trains_by_key.items():
        if diag_key not in current_by_key:
            print(
                f"  [LOST] {old_train['direction']:10s} idx={old_train['station_index']} "
                f"target={old_train['target_index']} state={old_train['state']} "
                f"(dernier stop='{old_stop}', delta={old_delta:.1f} min)",
                flush=True,
            )

    for diag_key, (train, stop_name, delta_minutes) in current_by_key.items():
        old = _prev_trains_by_key.get(diag_key)
        if old:
            old_train, _, _ = old
            target_changed = old_train["target_index"] != train["target_index"]
            state_changed = old_train["state"] != train["state"]
            in_loop = _is_loop_zone(train["station_index"]) or _is_loop_zone(train["target_index"])
            if target_changed or (state_changed and in_loop):
                print(
                    f"  [DIFF] {train['direction']:10s} "
                    f"{old_train['station_index']}->{old_train['target_index']} ({old_train['state']}) "
                    f"=> {train['station_index']}->{train['target_index']} ({train['state']}) "
                    f"[stop='{stop_name}', delta={delta_minutes:.1f} min]",
                    flush=True,
                )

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

    print(
        f"[DIAG] brutes={len(journeys)} | "
        f"no_calls={skipped_no_calls} | dir_ignore={skipped_direction} | station_inconnue={skipped_station} | "
        f"filtre_delta={skipped_delta} | terminus_ignores={skipped_terminus} | candidats={len(candidates)} | "
        f"ecrasees_dedup={dropped_dedup} | hold_actives={kept_by_hold} | hold_expirees={expired_hold} | "
        f"FINAL={len(deduped)}",
        flush=True,
    )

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
    global _last_fetch_ts, _fetch_in_progress

    now_ts = time.time()
    with _fetch_lock:
        should_start = (
            not _fetch_in_progress
            and now_ts >= _backoff_until_ts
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

    return jsonify(payload)


SIMU_HTML = """<!DOCTYPE html>
<html lang="fr">
<head>
  <meta charset="UTF-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1.0" />
  <title>Simulateur LED — Ligne 10</title>
  <style>
    :root {
      --bg: #0b0f17; --panel: #131a26; --panel-2: #1a2333;
      --text: #e5e7eb; --muted: #9ca3af; --accent: #38bdf8; --border: #263248;
    }
    * { box-sizing: border-box; }
    body { margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; background: var(--bg); color: var(--text); padding: 18px; }
    .wrap { max-width: 1180px; margin: 0 auto; display: grid; gap: 14px; }
    .card { background: var(--panel); border: 1px solid var(--border); border-radius: 12px; padding: 15px; }
    h1 { margin: 0 0 4px; font-size: 1.2rem; }
    .sub { color: var(--muted); font-size: 0.85rem; }
    .grid-2 { display: grid; grid-template-columns: 1.35fr 1fr; gap: 14px; }
    @media (max-width: 900px) { .grid-2 { grid-template-columns: 1fr; } }
    .row { display: flex; flex-wrap: wrap; gap: 8px; align-items: center; margin-top: 10px; }
    button { background: var(--panel-2); color: var(--text); border: 1px solid var(--border); border-radius: 8px; padding: 7px 11px; font-size: 0.84rem; cursor: pointer; }
    button.active { border-color: var(--accent); background: #0c2d42; color: #e0f2fe; }
    .strip { display: grid; grid-template-columns: repeat(23, minmax(0, 1fr)); gap: 5px; margin-top: 12px; }
    .led-cell { background: #0e1420; border: 1px solid var(--border); border-radius: 8px; padding: 6px 2px; text-align: center; cursor: pointer; }
    .bulb { width: 16px; height: 16px; border-radius: 50%; margin: 0 auto 4px; background: #111; }
    .idx { font-size: 0.7rem; font-weight: 700; }
    .name { font-size: 0.6rem; color: var(--muted); white-space: nowrap; overflow: hidden; text-overflow: ellipsis; }
    .kpis { display: grid; grid-template-columns: repeat(4, 1fr); gap: 8px; margin-top: 10px; }
    .kpi { background: var(--panel-2); border-radius: 8px; padding: 9px; }
    .kpi .l { font-size: 0.72rem; color: var(--muted); }
    .kpi .v { font-size: 1.02rem; font-weight: 700; margin-top: 2px; }
    pre { background: #090d14; border: 1px solid var(--border); border-radius: 8px; padding: 10px; font-size: 0.74rem; max-height: 240px; overflow: auto; margin: 8px 0 0; }
    label.range { display: flex; align-items: center; gap: 6px; font-size: 0.82rem; color: var(--muted); }
  </style>
</head>
<body>
  <div class="wrap">
    <div class="card">
      <h1>Simulateur LED — Ligne 10 (hébergé sur Render)</h1>
      <div class="sub"><span style="color:#ff6400">● BOULOGNE</span> · <span style="color:#c084fc">● AUSTERLITZ</span> · Endpoint : <code>/ligne10/status</code></div>
      <div class="kpis">
        <div class="kpi"><div class="l">Mode</div><div class="v" id="kpi-mode">realtime</div></div>
        <div class="kpi"><div class="l">En direct rames</div><div class="v" id="kpi-count">0</div></div>
        <div class="kpi"><div class="l">Croisements</div><div class="v" id="kpi-cross">0</div></div>
        <div class="kpi"><div class="l">Cache</div><div class="v" id="kpi-cache">—</div></div>
      </div>
      <div class="strip" id="strip"></div>
    </div>
    <div class="grid-2">
      <div class="card">
        <strong>Motifs</strong>
        <div class="row" id="mode-buttons">
          <button data-mode="realtime" class="active">Temps réel</button>
          <button data-mode="wave_boot">Vague démarrage</button>
          <button data-mode="wave">Vague continue</button>
          <button data-mode="chase">Chenillard</button>
          <button data-mode="breathe">Respiration</button>
          <button data-mode="pingpong">Ping-Pong</button>
          <button data-mode="off">Éteint</button>
        </div>
        <div class="row" style="margin-top:12px;">
          <label class="range">Luminosité <input id="brightness" type="range" min="0.1" max="1" step="0.05" value="0.85"></label>
          <label class="range">Vitesse <input id="speed" type="range" min="0.5" max="2.5" step="0.1" value="1.0"></label>
        </div>
        <div class="row" style="margin-top:12px;">
          <button id="src-api" class="active">API Render (10s)</button>
          <button id="src-sim">Simulation locale</button>
          <button id="btn-refresh">Actualiser</button>
        </div>
        <div class="row">
          <button onclick="loadPreset('crossing_stop')">Croisement à quai</button>
          <button onclick="loadPreset('crossing_move')">Croisement approche</button>
          <button onclick="loadPreset('loop')">Boucle Auteuil</button>
        </div>
        <div class="sub" id="status-line" style="margin-top:10px;">En attente…</div>
      </div>
      <div class="card">
        <strong>JSON brut reçu</strong>
        <pre id="raw-json">{}</pre>
      </div>
    </div>
  </div>
  <script>
    const NUM_LEDS = 23;
    const STATIONS = ["Austerlitz","Jussieu","Card. Lemoine","Maubert","Cluny","Odéon","Mabillon","Sèvres-Bab.","Vaneau","Duroc","Ségur","La Motte","Émile Zola","Ch. Michels","Javel","Ég. Auteuil","M.-A. Auteuil","Pte Auteuil","Jean Jaurès","Boulogne","M.-A. Molitor","Chardon","Mirabeau"];
    const ROUTE_BOULOGNE = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19];
    const ROUTE_AUSTERLITZ = [19,18,20,21,22,14,13,12,11,10,9,8,7,6,5,4,3,2,1,0];
    const ORANGE = [255,100,0], VIOLET = [148,0,211], CYAN = [0,210,255];
    let mode = "realtime", source = "api", timer = null, localTrains = [], smoothed = new Map();
    const strip = document.getElementById("strip"), bulbs = [];
    for (let i = 0; i < NUM_LEDS; i++) {
      const c = document.createElement("div"); c.className = "led-cell";
      c.innerHTML = `<div class="bulb"></div><div class="idx">#${i}</div><div class="name">${STATIONS[i]}</div>`;
      c.onclick = () => toggleLocal(i); strip.appendChild(c); bulbs.push(c.querySelector(".bulb"));
    }
    function toggleLocal(idx) {
      source = "sim"; syncSource();
      const pos = localTrains.findIndex(t => t.station_index === idx);
      if (pos >= 0) localTrains.splice(pos, 1);
      else localTrains.push({ id: Date.now()%100, station_index: idx, target_index: idx, direction: idx<11?"BOULOGNE":"AUSTERLITZ", state: "STOPPED" });
      ingest(localTrains, { ok: true, source: "local", trains: localTrains });
    }
    function loadPreset(name) {
      source = "sim"; syncSource();
      if (name === "crossing_stop") localTrains = [{id:1,station_index:9,target_index:9,direction:"BOULOGNE",state:"STOPPED"},{id:2,station_index:9,target_index:9,direction:"AUSTERLITZ",state:"STOPPED"}];
      else if (name === "crossing_move") localTrains = [{id:3,station_index:7,target_index:8,direction:"BOULOGNE",state:"MOVING"},{id:4,station_index:9,target_index:8,direction:"AUSTERLITZ",state:"MOVING"}];
      else localTrains = [{id:5,station_index:16,target_index:17,direction:"BOULOGNE",state:"MOVING"},{id:6,station_index:20,target_index:21,direction:"AUSTERLITZ",state:"MOVING"},{id:7,station_index:22,target_index:14,direction:"AUSTERLITZ",state:"MOVING"}];
      ingest(localTrains, { ok: true, source: "local", trains: localTrains });
    }
    function syncSource() {
      document.getElementById("src-api").classList.toggle("active", source === "api");
      document.getElementById("src-sim").classList.toggle("active", source === "sim");
      if (timer) { clearInterval(timer); timer = null; }
      if (source === "api") { fetchApi(); timer = setInterval(fetchApi, 10000); }
    }
    async function fetchApi() {
      if (source !== "api") return;
      try {
        const res = await fetch("/ligne10/status?debug=1", { cache: "no-store" });
        const data = await res.json();
        document.getElementById("raw-json").textContent = JSON.stringify(data, null, 2);
        document.getElementById("kpi-cache").textContent = data.cache_age_seconds != null ? `${data.cache_age_seconds}s` : "—";
        ingest(Array.isArray(data.trains) ? data.trains : [], data);
        document.getElementById("status-line").textContent = `Render OK · ${data.live_count ?? 0} rames · ${new Date().toLocaleTimeString()}`;
      } catch (e) {
        document.getElementById("status-line").textContent = `Erreur : ${e.message} (rétention 14s)`;
      }
    }
    function ingest(trains, payload) {
      const now = performance.now();
      for (const t of trains) smoothed.set(`${t.direction}:${t.id ?? t.station_index}`, { train: t, lastSeenMs: now });
      for (const [k, v] of smoothed.entries()) if (now - v.lastSeenMs > 14000) smoothed.delete(k);
      if (payload && payload.source === "local") {
        document.getElementById("raw-json").textContent = JSON.stringify(payload, null, 2);
        document.getElementById("kpi-cache").textContent = "local";
      }
    }
    document.querySelectorAll("#mode-buttons button").forEach(b => b.onclick = () => {
      mode = b.dataset.mode;
      document.querySelectorAll("#mode-buttons button").forEach(x => x.classList.toggle("active", x === b));
      document.getElementById("kpi-mode").textContent = mode;
    });
    document.getElementById("src-api").onclick = () => { source = "api"; syncSource(); };
    document.getElementById("src-sim").onclick = () => { source = "sim"; syncSource(); };
    document.getElementById("btn-refresh").onclick = () => source === "api" ? fetchApi() : ingest(localTrains, { ok: true, source: "local", trains: localTrains });
    const scale = (rgb, k) => [Math.round(rgb[0]*k), Math.round(rgb[1]*k), Math.round(rgb[2]*k)];
    function render(nowMs) {
      const bright = parseFloat(document.getElementById("brightness").value);
      const speed = parseFloat(document.getElementById("speed").value);
      const t = (nowMs / 1000) * speed;
      const frame = Array.from({ length: NUM_LEDS }, () => [0,0,0]);
      let crossings = 0;
      if (mode === "wave_boot") {
        const path = [...ROUTE_BOULOGNE, ...ROUTE_AUSTERLITZ.slice(1)];
        const head = Math.floor(t * 14) % path.length;
        for (let k = 0; k < 4; k++) frame[path[(head - k + path.length) % path.length]] = scale(head < ROUTE_BOULOGNE.length ? ORANGE : VIOLET, 1 - k * 0.22);
      } else if (mode === "wave") {
        for (let i = 0; i < NUM_LEDS; i++) { const w = 0.5 + 0.5 * Math.sin(i * 0.45 - t * 2.4); frame[i] = [Math.round(ORANGE[0]*w+VIOLET[0]*(1-w)), Math.round(ORANGE[1]*w+VIOLET[1]*(1-w)), Math.round(ORANGE[2]*w+VIOLET[2]*(1-w))]; }
      } else if (mode === "chase") {
        const pos = Math.floor(t * 9) % NUM_LEDS;
        for (let d = -2; d <= 2; d++) frame[(pos + d + NUM_LEDS) % NUM_LEDS] = scale(CYAN, 1 - Math.abs(d)*0.35);
      } else if (mode === "breathe") {
        const p = 0.25 + 0.75 * (0.5 + 0.5 * Math.sin(t * 2.0));
        for (let i = 0; i < NUM_LEDS; i++) frame[i] = scale(i % 2 === 0 ? ORANGE : VIOLET, p);
      } else if (mode === "pingpong") {
        const span = (NUM_LEDS - 1) * 2, raw = Math.floor(t * 12) % span, pos = raw < NUM_LEDS ? raw : span - raw;
        frame[pos] = raw < NUM_LEDS ? ORANGE : VIOLET;
      } else if (mode === "realtime") {
        const slots = Array.from({ length: NUM_LEDS }, () => ({ oStop:false, vStop:false, oMove:false, vMove:false }));
        let active = 0;
        for (const [k, e] of smoothed.entries()) {
          if (nowMs - e.lastSeenMs > 14000) { smoothed.delete(k); continue; }
          const tr = e.train, idx = Number(tr.station_index), target = Number(tr.target_index ?? idx);
          if (Number.isNaN(idx) || idx < 0 || idx >= NUM_LEDS) continue;
          active++;
          const isO = tr.direction === "BOULOGNE";
          if (tr.state === "STOPPED") { if (isO) slots[idx].oStop = true; else slots[idx].vStop = true; }
          else { const dest = (target >= 0 && target < NUM_LEDS) ? target : idx; if (isO) slots[dest].oMove = true; else slots[dest].vMove = true; }
        }
        const pulse = 0.35 + 0.65 * (0.5 + 0.5 * Math.sin(t * 5.0));
        const altFast = Math.floor(t * 3.5) % 2 === 0, altSlow = Math.floor(t * 1.8) % 2 === 0;
        for (let i = 0; i < NUM_LEDS; i++) {
          const s = slots[i], oAny = s.oStop || s.oMove, vAny = s.vStop || s.vMove;
          if (oAny && vAny) { crossings++; frame[i] = (s.oStop && s.vStop) ? (altSlow ? ORANGE : VIOLET) : scale(altFast ? ORANGE : VIOLET, pulse); }
          else if (s.oStop) frame[i] = ORANGE;
          else if (s.vStop) frame[i] = VIOLET;
          else if (s.oMove) frame[i] = scale(ORANGE, pulse);
          else if (s.vMove) frame[i] = scale(VIOLET, pulse);
        }
        document.getElementById("kpi-count").textContent = String(active);
      }
      if (mode !== "realtime") document.getElementById("kpi-count").textContent = String(smoothed.size);
      document.getElementById("kpi-cross").textContent = String(crossings);
      for (let i = 0; i < NUM_LEDS; i++) {
        const [r,g,b] = scale(frame[i], bright);
        bulbs[i].style.background = `rgb(${r},${g},${b})`;
        bulbs[i].style.boxShadow = (r+g+b) > 20 ? `0 0 12px rgba(${r},${g},${b},0.85)` : "none";
      }
      requestAnimationFrame(render);
    }
    syncSource();
    requestAnimationFrame(render);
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
