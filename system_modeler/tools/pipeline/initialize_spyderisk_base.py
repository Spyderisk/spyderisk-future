import requests
from pathlib import Path

# -------------------------------
# CONFIGURATION
# -------------------------------
FUSEKI_URL = "http://localhost:3030/spyderisk_v1.4"
DATA_URL = f"{FUSEKI_URL}/data"
UPDATE_URL = f"{FUSEKI_URL}/update"

# Directory locations
BASE_DIR = Path(__file__).resolve().parent
BASE_MODEL_DIR = BASE_DIR / "base_model"

# Base models (loaded only once)
BASE_MODELS = {
    "core_model.ttl": "urn:spyderisk:core",
    "domain_model.ttl": "urn:spyderisk:domain",
    "structural_model.ttl": "urn:spyderisk:structural",
}

# -------------------------------
# HELPER FUNCTIONS
# -------------------------------
def drop_graph(graph_uri):
    """Drop a named graph before reloading it."""
    print(f"Dropping graph {graph_uri} ...")
    q = f"DROP GRAPH <{graph_uri}>"
    r = requests.post(UPDATE_URL, data={"update": q})
    if r.status_code == 200:
        print(f"Dropped {graph_uri}")
    else:
        print(f"Failed to drop {graph_uri}: {r.status_code}")

def upload_ttl_to_graph(file_path, graph_uri):
    """Upload a TTL file into a named graph via Fuseki Graph Store Protocol."""
    ttl_data = Path(file_path).read_text(encoding="utf-8")
    print(f"Uploading {file_path} → {graph_uri}")
    r = requests.put(
        f"{DATA_URL}?graph={graph_uri}",
        data=ttl_data,
        headers={"Content-Type": "text/turtle"}
    )
    r.raise_for_status()
    print(f"Uploaded {file_path}\n")

# -------------------------------
# MAIN EXECUTION
# -------------------------------
if __name__ == "__main__":
    print("\nInitializing Spyderisk base models\n")

    # Drop and reload base graphs
    for file, graph in BASE_MODELS.items():
        file_path = BASE_MODEL_DIR / file
        drop_graph(graph)
        upload_ttl_to_graph(file_path, graph)

    print("All base models loaded successfully into Fuseki.\n")
