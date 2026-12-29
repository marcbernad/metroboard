from datetime import datetime, timezone
import os
import re
import threading
import time
import unicodedata
from flask import Flask, jsonify
from flask_cors import CORS
import requests

app = Flask(__name__)
CORS(app)  # Autorise le navigateur / simulateur à lire votre JSON

API_KEY = os.environ.get("PRIM_API_KEY")
PRIM_URL = "https://prim.iledefrance-mobilites.fr/marketplace/requete-ligne"
LINE_REF = "STIF:Line::C01380:"

CACHE_TTL_SECONDS = 5
MAX_STALE_SECONDS = 45
HOLD_SECONDS = 0.0
STATE_FLIP_HOLD_SECONDS = 15.0
MEMORY_TTL_SECONDS = 60.0

# Fenêtre d'affichage (en minutes) autour de l'heure estimée sur calls[0]
DELTA_MIN = -0.5
DELTA_MAX = 4.0

_last_fetch_ts = 0.0
_last_success_ts = 0.0
_cached_payload = {
    "trains": [],
    "live_count": 0,
    "ok": False,
    "cache_age_seconds": None,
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

_state_memory = {}
_target_memory = {}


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


def _stabilize_state(key: tuple, station_idx: int, target_idx: int, state: str, now_ts: float) -> str:
    if station_idx == target_idx:
        return "STOPPED"
    if (key[0] == "BOULOGNE" and station_idx == 19) or (key[0] == "AUSTERLITZ" and station_idx == 0):
        return "STOPPED"

    prev = _state_memory.get(key)
    if prev is None:
        _state_memory[key] = {"state": state, "station": station_idx, "ts": now_ts}
        return state

    if prev["station"] != station_idx:
        _state_memory[key] = {"state": state, "station": station_idx, "ts": now_ts}
        return state

    if prev["state"] != state and (now_ts - prev["ts"]) < STATE_FLIP_HOLD_SECONDS:
        return prev["state"]

    _state_memory[key] = {"state": state, "station": station_idx, "ts": now_ts}
    return state


def _stabilize_target(key: tuple, station_idx: int, target_idx: int, direction: str, now_ts: float) -> int:
    if _is_loop_zone(station_idx) or _is_loop_zone(target_idx):
        _target_memory[key] = {"station": station_idx, "target": target_idx, "ts": now_ts}
        return target_idx

    route = ROUTE_BOULOGNE if direction == "BOULOGNE" else ROUTE_AUSTERLITZ
    prev = _target_memory.get(key)
    if prev is None:
        _target_memory[key] = {"station": station_idx, "target": target_idx, "ts": now_ts}
        return target_idx

    if prev["station"] == station_idx and prev["target"] != target_idx:
        if (now_ts - prev["ts"]) < STATE_FLIP_HOLD_SECONDS:
            if prev["target"] in route and target_idx in route:
                if abs(route.index(prev["target"]) - route.index(target_idx)) == 1:
                    return prev["target"]

    _target_memory[key] = {"station": station_idx, "target": target_idx, "ts": now_ts}
    return target_idx


def _cleanup_memories(now_ts: float):
    for store in (_state_memory, _target_memory):
        expired = [k for k, v in store.items() if (now_ts - v["ts"]) > MEMORY_TTL_SECONDS]
        for k in expired:
            del store[k]


def fetch_live_ligne10():
    global _last_seen_idx, _last_route_pos, _prev_trains_by_key, _train_memory

    if not API_KEY:
        print("[PRIM] PRIM_API_KEY manquante dans l'environnement.", flush=True)
        return None

    headers = {
        "apikey": API_KEY,
        "Accept": "application/json",
        "User-Agent": "Metroboard-L10/2.9",
    }

    t0 = time.time()
    resp = _http_session.get(
        PRIM_URL,
        headers=headers,
        params={"LineRef": LINE_REF},
        timeout=12,
    )
    elapsed = time.time() - t0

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
    _cleanup_memories(now_ts)
    seen_this_cycle = set()
    candidates = []

    skipped_no_calls = 0
    skipped_direction = 0
    skipped_station = 0
    skipped_delta = 0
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
                if abs(cur_pos - prev_pos) > 2:
                    _last_route_pos[direction][journey_key] = cur_pos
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

        target_idx = _stabilize_target(key, station_idx, target_idx, direction, now_ts)
        state = _stabilize_state(key, station_idx, target_idx, state, now_ts)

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

        candidates.append((abs(delta_minutes), key, train_obj, stop_name, delta_minutes))

    candidates.sort(key=lambda item: item[0])
    best_by_slot = {}
    for _, key, train, stop_name, delta_minutes in candidates:
        slot = (train["direction"], train["station_index"])
        if slot not in best_by_slot:
            best_by_slot[slot] = (key, train, stop_name, delta_minutes)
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
                best_by_slot[slot] = (key, held_train, entry["stop_name"], entry["delta"])
                kept_by_hold += 1
        elif age > MEMORY_TTL_SECONDS:
            expired_keys.append(key)

    for key in expired_keys:
        del _train_memory[key]
        expired_hold += 1

    deduped = []
    for _, train, stop_name, delta_minutes in best_by_slot.values():
        deduped.append(train)
        print(
            f"  Rame #{train['id']:02d} [{train['direction']:10s}] {train['state']:7s} | "
            f"idx={train['station_index']} -> target={train['target_index']} "
            f"[prochain={stop_name}, dans {delta_minutes:.1f} min]",
            flush=True,
        )

    current_by_key = {}
    for _, train, stop_name, delta_minutes in best_by_slot.values():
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

    print(
        f"[DIAG] brutes={len(journeys)} | "
        f"no_calls={skipped_no_calls} | dir_ignore={skipped_direction} | station_inconnue={skipped_station} | "
        f"filtre_delta={skipped_delta} | candidats={len(candidates)} | "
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
        if age is None or age > MAX_STALE_SECONDS:
            payload["ok"] = False

    return jsonify(payload)


if __name__ == "__main__":
    port = int(os.environ.get("PORT", 5001))
    app.run(host="0.0.0.0", port=port)
