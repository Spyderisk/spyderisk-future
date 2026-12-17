#!/usr/bin/env python3
"""Run one generation stage of a domain model's rules on a Fuseki server.

pipeline/ holds the upload / update / export helpers of the SPARQL pipeline.
They look for their models and rules beside themselves, so this loads
run_spyderisk_pipeline.py with that one assignment pointed here, and calls its
helpers.

  structural   tangible model  -> structural model
      load core, the structural part of the domain model, and the tangible
      model; run the manifest's `structural`
      rules; write the tangible model together with what they derived.

  causal       structural model -> causal model
      load core, both parts of the domain model, and the structural model; run the manifest's `causal`
      rules; write the causal graph.

The rules run to their closure: the stage's rules are run in the manifest's
order, and the whole list again, until a run adds nothing.  A rule may use what
another makes, so the result must not depend on the order they are listed in;
repeating the list is what makes it so.  It stops because the rules build their
IRIs from names, so a second run of a rule at the same match adds no triple.

A Fuseki dataset called spyderisk_v1.4 must be listening on localhost:3030
(pipeline.sh starts one).

Usage:
  generate.py structural --domain DIR --in tangible_model.ttl --out structural_model.ttl
  generate.py causal     --domain DIR --in structural_model.ttl --out causal_model.ttl
"""

from __future__ import annotations

import argparse
import re
import sys
import tempfile
from pathlib import Path

import requests

from domain import Domain

HERE = Path(__file__).resolve().parent
CORE = HERE / "core" / "core_model.ttl"

STRUCTURAL_GRAPH = "urn:spyderisk:structural"

def load_pipeline():
    """run_spyderisk_pipeline.py, with its BASE_DIR pointed here."""
    src = (HERE / "pipeline" / "run_spyderisk_pipeline.py").read_text(encoding="utf-8")
    src, n = re.subn(r'(?m)^BASE_DIR\s*=.*$', f"BASE_DIR = Path({str(HERE)!r})", src)
    if n != 1:
        sys.exit("pipeline/run_spyderisk_pipeline.py: BASE_DIR line not found")
    ns: dict = {"__name__": "spyderisk_pipeline"}   # not __main__: its own flow is not run
    exec(compile(src, "run_spyderisk_pipeline.py", "exec"), ns)
    return type("Pipeline", (), ns)


def export_union(p, graphs: list[str], out: Path) -> None:
    body = " UNION ".join(f"{{ GRAPH <{g}> {{ ?s ?p ?o }} }}" for g in graphs)
    r = requests.post(p.QUERY_URL, data=f"CONSTRUCT {{ ?s ?p ?o }} WHERE {{ {body} }}".encode(),
                      headers={"Content-Type": "application/sparql-query",
                               "Accept": "text/turtle"}, timeout=60)
    r.raise_for_status()
    out.write_text(r.text, encoding="utf-8")


MAX_ROUNDS = 20


def size(p, graphs: list[str]) -> int:
    """The number of triples in these graphs."""
    body = " UNION ".join(f"{{ GRAPH <{g}> {{ ?s ?p ?o }} }}" for g in graphs)
    r = requests.post(p.QUERY_URL, data=f"SELECT (COUNT(*) AS ?n) WHERE {{ {body} }}".encode(),
                      headers={"Content-Type": "application/sparql-query",
                               "Accept": "application/sparql-results+json"}, timeout=60)
    r.raise_for_status()
    return int(r.json()["results"]["bindings"][0]["n"]["value"])


def run_to_closure(p, rules: list[Path], graphs: list[str]) -> int:
    """Run the rules, then again, until a run adds nothing; return the number of runs."""
    for n in range(1, MAX_ROUNDS + 1):
        before = size(p, graphs)
        for rule in rules:
            print(f"rule {rule.name}")
            p.run_sparql_update(rule)
        if size(p, graphs) == before:
            return n
    sys.exit(f"no closure after {MAX_ROUNDS} runs of the rules")


def main(argv=None) -> None:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawTextHelpFormatter)
    ap.add_argument("stage", choices=("structural", "causal"))
    ap.add_argument("--domain", type=Path, required=True, help="the domain folder")
    ap.add_argument("--in", dest="inp", type=Path, required=True)
    ap.add_argument("--out", type=Path, required=True)
    args = ap.parse_args(argv)

    dom = Domain(args.domain)
    p = load_pipeline()
    args.out.parent.mkdir(parents=True, exist_ok=True)

    print(f"Fuseki: {p.FUSEKI_URL}   stage: {args.stage}   domain: {dom.name}")
    p.upload_ttl_to_graph(CORE, "urn:spyderisk:core")
    with tempfile.TemporaryDirectory() as tmp:
        # The stage's parts of the domain model go up as one graph.
        model = Path(tmp) / "domain_model.ttl"
        model.write_text("\n".join(m.read_text(encoding="utf-8")
                                   for m in dom.model_paths(args.stage)), encoding="utf-8")
        p.upload_ttl_to_graph(model, "urn:spyderisk:domain")
    p.upload_ttl_to_graph(args.inp, STRUCTURAL_GRAPH)
    p.drop_graph(p.CAUSAL_GRAPH)

    graphs = [STRUCTURAL_GRAPH, p.CAUSAL_GRAPH]
    runs = run_to_closure(p, list(dom.rule_paths(args.stage)), graphs)
    print(f"closure after {runs} runs of the rules")
    if args.stage == "causal":
        unlisted = dom.unlisted()
        if unlisted:
            print("not run (not in the manifest):", ", ".join(unlisted))
        p.export_graph(p.CAUSAL_GRAPH, args.out)
    else:
        export_union(p, [STRUCTURAL_GRAPH, p.CAUSAL_GRAPH], args.out)
        print(f" Saved to {args.out}\n")


if __name__ == "__main__":
    main()
