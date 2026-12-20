import os
import requests
from flask import Flask, jsonify

app = Flask(__name__)

PRIM_API_KEY = os.environ.get("PRIM_API_KEY", "")
PRIM_URL = "https://prim.iledefrance-mobilites.fr/marketplace/stop-monitoring"
LINE_FILTER = "C01372"
NUM_STATIONS = 23

STATIONS_L10 = {
    "Gare d'Austerlitz": 0,
    "Jussieu": 1,
    "Cardinal Lemoine": 2,
    "Maubert - Mutualité": 3,
    "Cluny - La Sorbonne": 4,
    "Odéon": 5,
    "Mabillon": 6,
    "Sèvres - Babylone": 7,
    "Vaneau": 8,
    "Duroc": 9,
    "Ségur": 10,
    "La Motte-Picquet - Grenelle": 11,
    "Avenue Émile Zola": 12,
    "Charles Michels": 13,
    "Javel - André Citroën": 14,
    "Église d'Auteuil": 15,
    "Michel-Ange - Auteuil": 16,
    "Porte d'Auteuil": 17,
    "Boulogne - Jean Jaurès": 18,
    "Boulogne - Pont de Saint-Cloud": 19,
    "Michel-Ange - Molitor": 20,
    "Chardon-Lagache": 21,
    "Mirabeau": 22,
}

STATIONS_REF = [
    {"name": "Gare d'Austerlitz", "ref": "STIF:StopPoint:Q:471:", "default_idx": 0},
    {"name": "Sèvres - Babylone", "ref": "STIF:StopPoint:Q:481:", "default_idx": 7},
    {"name": "Javel - André Citroën", "ref": "STIF:StopPoint:Q:488:", "default_idx": 14},
    {"name": "Boulogne - Pont de Saint-Cloud", "ref": "STIF:StopPoint:Q:501:", "default_idx": 19},
]


def build_trains_from_prim():
    headers = {
        "apikey": PRIM_API_KEY,
        "Accept": "application/json",
        "User-Agent": "Metroboard-L10/1.0",
    }

    trains_detectes = []
    vues = set()
    train_id = 1

    for station in STATIONS_REF:
        try:
            resp = requests.get(
                PRIM_URL,
                headers=headers,
                params={"MonitoringRef": station["ref"]},
                timeout=5,
            )
            if resp.status_code != 200:
                print(f"[{station['name']}] HTTP {resp.status_code}")
                continue

            data = resp.json()
            for delivery in data.get("StopMonitoringDelivery", []):
                for visit in delivery.get("MonitoredStopVisit", []):
                    journey = visit.get("MonitoredVehicleJourney", {})
                    line_ref = journey.get("LineRef", {}).get("value", "")
                    if LINE_FILTER not in line_ref:
                        continue

                    dest_list = journey.get("DestinationName", [])
                    destination = dest_list[0].get("value", "") if dest_list else ""

                    monitored_call = journey.get("MonitoredCall", {})
                    stop_list = monitored_call.get("StopPointName", [])
                    stop_name = stop_list[0].get("value", station["name"]) if stop_list else station["name"]
                    vehicle_at_stop = bool(monitored_call.get("VehicleAtStop", False))

                    station_idx = STATIONS_L10.get(stop_name, station["default_idx"])
                    station_idx = max(0, min(NUM_STATIONS - 1, station_idx))

                    direction = (
                        "BOULOGNE"
                        if ("Boulogne" in destination or "Pont" in destination)
                        else "AUSTERLITZ"
                    )

                    # Calcul de la cible avec bornage aux extrémités
                    if direction == "AUSTERLITZ":
                        target_idx = station_idx - 1 if station_idx > 0 else station_idx
                    else:
                        target_idx = station_idx + 1 if station_idx < NUM_STATIONS - 1 else station_idx

                    # Évite les terminus figés en MOVING
                    if target_idx == station_idx:
                        state = "STOPPED"
                    else:
                        state = "STOPPED" if vehicle_at_stop else "MOVING"

                    cle = (station_idx, target_idx, direction, state)
                    if cle not in vues:
                        vues.add(cle)
                        trains_detectes.append({
                            "id": train_id,
                            "station_index": station_idx,
                            "target_index": target_idx,
                            "direction": direction,
                            "state": state,
                        })
                        train_id += 1
        except Exception as exc:
            print(f"Erreur sur {station['name']} : {exc}")

    return trains_detectes


@app.route("/ligne10/status", methods=["GET"])
def get_ligne10_status():
    trains = build_trains_from_prim()
    return jsonify({"trains": trains, "live_count": len(trains)})


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5001)
