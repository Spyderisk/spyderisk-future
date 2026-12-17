#!/usr/bin/env bash
# Regenerate the recorded outputs of the SPARQL pipeline for the cross-check
# corpus: for each modules/turtle/test/fixtures/corpus/NAME/tangible_model.ttl, the structural
# and causal models the Fuseki engine writes, kept beside it as
# fuseki-structural.ttl and fuseki-causal.ttl.
#
# The cross-check test compares the Haskell engine with these, so it needs no
# server; run this when a rule of the bundled domain changes, then review the
# diff.  Needs what pipeline.sh needs.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"     # system_modeler/
CORPUS="$(cd "$HERE/../modules/turtle/test/fixtures/corpus" && pwd)"
DOMAIN="$HERE/examples/domains/base_model_1.8"

for dir in "$CORPUS"/*/; do
  name="$(basename "$dir")"
  ws="$(mktemp -d)"
  cp "$dir/tangible_model.ttl" "$ws/tangible_model.ttl"
  "$HERE/pipeline.sh" init "$ws" --domain "$DOMAIN" >/dev/null
  "$HERE/pipeline.sh" structural "$ws" >/dev/null
  "$HERE/pipeline.sh" causal "$ws" >/dev/null
  cp "$ws/generated/structural_model.ttl" "$dir/fuseki-structural.ttl"
  cp "$ws/generated/causal_model.ttl"     "$dir/fuseki-causal.ttl"
  echo "$name: $(grep -c . "$dir/fuseki-causal.ttl") lines of causal model"
done
