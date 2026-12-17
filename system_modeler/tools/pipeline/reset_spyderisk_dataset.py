import requests

# --- Fuseki dataset configuration ---
FUSEKI_URL = "http://localhost:3030/spyderisk_v1.4"
UPDATE_URL = f"{FUSEKI_URL}/update"

# --- Named graphs to clear ---
# You can list all graphs you want to remove before a fresh run
GRAPHS_TO_CLEAR = [
    "urn:spyderisk:core",
    "urn:spyderisk:domain",
    "urn:spyderisk:structural",
    "urn:spyderisk:causal_model"
]

def drop_graph(graph_uri):
    """Drop a single named graph from Fuseki."""
    print(f"Dropping graph <{graph_uri}> ...")
    query = f"DROP GRAPH <{graph_uri}>"
    r = requests.post(UPDATE_URL, data={"update": query})
    if r.status_code == 200:
        print(f"Graph <{graph_uri}> removed successfully.\n")
    else:
        print(f"Failed to drop <{graph_uri}>: {r.status_code} {r.text}\n")

def drop_all_named_graphs():
    """Completely reset the dataset by dropping all named graphs."""
    print("Dropping *all* named graphs (use carefully!) ...")
    query = "DROP ALL"
    r = requests.post(UPDATE_URL, data={"update": query})
    if r.status_code == 200:
        print("All graphs cleared.\n")
    else:
        print(f"Failed to drop all graphs: {r.status_code} {r.text}\n")

if __name__ == "__main__":
    print("Starting dataset cleanup\n")

    # Option 1: Drop specific graphs only
    for graph in GRAPHS_TO_CLEAR:
        drop_graph(graph)

    # Option 2: Uncomment to nuke everything
    # drop_all_named_graphs()

    print("Dataset reset completed.")
