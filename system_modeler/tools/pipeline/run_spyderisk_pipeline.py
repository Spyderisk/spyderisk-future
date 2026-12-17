import requests
from pathlib import Path

# -------------------------------
# FUSEKI ENDPOINTS (unchanged)
# -------------------------------
FUSEKI_URL = "http://localhost:3030/spyderisk_v1.4"
DATA_URL   = f"{FUSEKI_URL}/data"
UPDATE_URL = f"{FUSEKI_URL}/update"
QUERY_URL  = f"{FUSEKI_URL}/query"

# -------------------------------
# DIRECTORY LAYOUT (added)
# -------------------------------
BASE_DIR    = Path(__file__).resolve().parent
MODELS_DIR  = BASE_DIR / "base_model"
RULES_DIR   = BASE_DIR / "inference_rules"
OUTPUT_DIR  = BASE_DIR / "output"
OUTPUT_DIR.mkdir(parents=True, exist_ok=True)

# -------------------------------
# CONFIG (your structure preserved)
# -------------------------------
# Set to False once you’ve initialized the base graphs with a separate script
UPLOAD_BASE = False

# Filenames (as before) → we’ll prefix directories at call sites
GRAPHS = {
    "core_model.ttl":       "urn:spyderisk:core",
    "domain_model.ttl":     "urn:spyderisk:domain",
    "structural_model.ttl": "urn:spyderisk:structural",
}

PROPERTY_INFERENCE_FILE = "Asset_property_inference.ttl"
THREAT_RULE_FILES = [
    "S.P.SBPS.3_threat_control_matching_pattern.ttl",
    "S.F.S.1_threat_control_matching_pattern.ttl",
    "S.F.SBS.0_threat_control_matching_pattern.ttl",
    "E.D.BnS.0_threat_control_matching_pattern.ttl",
    "E.D.SPES.6_threat_control_matching_pattern.ttl",
    "S.D.nBPS.0_threat_control_matching_pattern.ttl",
    "B.IS.BnUS.8_threat_control_matching_pattern.ttl",
    "S.E.pBPS.9_threat_control_matching_pattern.ttl",
    "S.IS.BPSoB.8_threat_control_matching_pattern.ttl"

]

CAUSAL_GRAPH = "urn:spyderisk:causal_model"

# -------------------------------
# HELPERS (unchanged)
# -------------------------------
def drop_graph(graph_uri):
    q = f"DROP GRAPH <{graph_uri}>"
    r = requests.post(UPDATE_URL, data={"update": q})
    r.raise_for_status()
    print(f" Dropped graph {graph_uri}")

def upload_ttl_to_graph(file_path, graph_uri):
    ttl_data = Path(file_path).read_text(encoding="utf-8")
    print(f" Uploading {graph_uri}")
    r = requests.put(f"{DATA_URL}?graph={graph_uri}",
                     data=ttl_data, headers={"Content-Type": "text/turtle"})
    r.raise_for_status()
    print(f"{graph_uri} Uploaded \n")

def run_sparql_update(file_path):
    query = Path(file_path).read_text(encoding="utf-8") 
    r = requests.post(UPDATE_URL, data={"update": query})
    r.raise_for_status()
    print(f" Completed \n")

def export_graph(graph_uri, output_file):
    print(f" Exporting {graph_uri}")
    construct = f"""
    CONSTRUCT {{ ?s ?p ?o }}
    WHERE {{
      GRAPH <{graph_uri}> {{ ?s ?p ?o }}
    }}
    """
    r = requests.post(
        QUERY_URL,
        data=construct.encode("utf-8"),
        headers={
            "Content-Type": "application/sparql-query",
            "Accept": "text/turtle",
        },
        timeout=60,
    )
    try:
        r.raise_for_status()
    except requests.HTTPError:
        print(" Export failed. Server says:\n", r.text)
        raise
    Path(output_file).write_text(r.text, encoding="utf-8")
    print(f" Saved to {output_file}\n")

# -------------------------------
# MAIN (same flow; only path prefixes added)
# -------------------------------
if __name__ == "__main__":
    print("Starting Spyderisk pipeline\n")

    # 0) (Optional) Upload base graphs from base_model/
    if UPLOAD_BASE:
        for file, graph in GRAPHS.items():
            upload_ttl_to_graph(MODELS_DIR / file, graph)

    # 1) Start with a clean causal graph for this run
    drop_graph(CAUSAL_GRAPH)

    # 2) Run property inference from inference_rules/
    run_sparql_update(RULES_DIR / PROPERTY_INFERENCE_FILE)

    # 3) Run threat matching rules from inference_rules/ (uncomment if needed)
    for rule_file in THREAT_RULE_FILES:
        run_sparql_update(RULES_DIR / rule_file)

    # 4) Export causal model to output/
    export_graph(CAUSAL_GRAPH, OUTPUT_DIR / "causal_model_output.ttl")

    print("All inference processes completed successfully.")
