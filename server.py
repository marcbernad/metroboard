from datetime import datetime, timezone
import re
import time
import unicodedata
from flask import Flask, jsonify
import requests
import os

app = Flask(__name__)

# Clé API PRIM (à ne pas partager publiquement, mais ici c'est un exemple)
API_KEY = os.environ.get("PRIM_API_KEY")
PRIM_URL = "https://prim.iledefrance-mobilites.fr/marketplace/requete-ligne"
LINE_REF = "STIF:Line::C01380:"

# Cache court (15s) pour protéger le quota PRIM si l'ESP32 appelle toutes les 2-3s
CACHE_TTL_SECONDS = 15
_last_fetch_ts = 0.0
_cached_payload = {"trains": [], "live_count": 0}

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
        # Python 3.7+ gère fromisoformat (avec 'Z' remplacé par '+00:00')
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
    return prev_idx, next_idx


def fetch_live_ligne10():
    headers = {
        "apikey": API_KEY,
        "Accept": "application/json",
        "User-Agent": "Metroboard-L10/2.0",
    }

    resp = requests.get(
        PRIM_URL,
        headers=headers,
        params={"LineRef": LINE_REF},
        timeout=8,
    )
    if resp.status_code != 200:
        print(f"[PRIM] Erreur HTTP {resp.status_code} : {resp.text[:200]}")
        return None

    data = resp.json()
    deliveries = (
        data.get("Siri", {})
        .get("ServiceDelivery", {})
        .get("EstimatedTimetableDelivery", [])
    )

    journeys = []
    for delivery in deliveries:
        for frame in delivery.get("EstimatedJourneyVersionFrame", []):
            journeys.extend(frame.get("EstimatedVehicleJourney", []))

    now = datetime.now(timezone.utc)
    live_trains = []
    train_id = 1

    for journey in journeys:
        calls = journey.get("EstimatedCalls", {}).get("EstimatedCall", [])
        if not calls:
            continue

        dest_list = journey.get("DestinationName", []) or journey.get("DirectionName", [])
        destination = dest_list[0].get("value", "") if dest_list else ""
        dest_norm = normalize_name(destination)

        if "boulogne" in dest_norm or "saint cloud" in dest_norm:
            direction = "BOULOGNE"
        elif "austerlitz" in dest_norm:
            direction = "AUSTERLITZ"
        else:
            continue


        # Le 1er appel de la liste est la prochaine station de la rame
        first_call = calls[0]
        stop_list = first_call.get("StopPointName", [])
        stop_name = stop_list[0].get("value", "") if stop_list else ""
        next_idx = resolve_station_index(stop_name)
        if next_idx is None:
            print(f"[WARN] Station non reconnue : stop_name='{stop_name}' | dest='{destination}'")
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

        # On ne garde que les rames à quai ou à moins de 4 minutes de leur prochain arrêt
        # (cela exclut les départs futurs encore garés au terminus dans 15-30 min)
        if not at_stop and not (-1.5 <= delta_minutes <= 4.0):
            continue

        prev_idx, after_next_idx = get_prev_and_next_on_route(next_idx, direction)

        if at_stop:
            station_idx = next_idx
            target_idx = after_next_idx
            state = "STOPPED"
        else:
            # La rame approche de next_idx : elle vient de prev_idx
            station_idx = prev_idx
            target_idx = next_idx
            state = "MOVING"

        print(
            f"  Rame #{train_id:02d} [{direction:10s}] {state:7s} | "
            f"idx={station_idx} ({STATIONS_ORDERED[station_idx]}) -> "
            f"target={target_idx} ({STATIONS_ORDERED[target_idx]}) "
            f"[prochain={stop_name}, dans {delta_minutes:.1f} min]"
        )

        live_trains.append({
            "id": train_id,
            "station_index": station_idx,
            "target_index": target_idx,
            "direction": direction,
            "state": state,
        })
        train_id += 1

        live_trains.append({
            "id": train_id,
            "station_index": station_idx,
            "target_index": target_idx,
            "direction": direction,
            "state": state,
        })
        train_id += 1

    # <-- ICI, une fois toutes les courses parcourues
    deduped = []
    seen = set()
    for t in live_trains:
        key = (t["station_index"], t["target_index"], t["direction"], t["state"])
        if key not in seen:
            seen.add(key)
            deduped.append(t)

    print(f"[PRIM] {len(journeys)} courses reçues -> {len(deduped)} rames actives sur la ligne.")
    return {
        "trains": deduped,
        "live_count": len(deduped),
    }


@app.route("/ligne10/status", methods=["GET"])
def get_ligne10_status():
    global _last_fetch_ts, _cached_payload

    now_ts = time.time()
    if now_ts - _last_fetch_ts >= CACHE_TTL_SECONDS:
        try:
            fresh = fetch_live_ligne10()
            if fresh is not None:
                _cached_payload = fresh
                _last_fetch_ts = now_ts
        except Exception as exc:
            print(f"[PRIM] Exception : {exc}")

    return jsonify(_cached_payload)


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5001)