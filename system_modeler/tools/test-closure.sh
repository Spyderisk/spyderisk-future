#!/usr/bin/env bash
# The SPARQL engine runs a stage's rules to their closure, so the order in the
# manifest does not matter.  `E.D.SPES.6` needs the LockedDoor class that
# `S.P.SBPS.3` makes; this runs the causal stage of the street-and-office model
# with S.P.SBPS.3 listed before it and after it, and requires the same causal
# model both times.  Needs what pipeline.sh needs (Java, Fuseki).
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"     # system_modeler/
LIB="$(cd "$HERE/.." && pwd)"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fail() { echo "test-closure: FAIL: $*" >&2; exit 1; }

DOMAIN="$HERE/examples/domains/base_model_1.8"
cp -r "$DOMAIN" "$T/swapped"
python3 - "$T/swapped/manifest.txt" <<'PY'
import sys
p = sys.argv[1]
lines = open(p).read().split("\n")
i = next(k for k, l in enumerate(lines) if l.startswith("causal") and l.endswith("S.P.SBPS.3.ttl"))
moved = lines.pop(i)
j = next(k for k, l in enumerate(lines) if l.startswith("causal") and l.endswith("E.D.SPES.6.ttl"))
lines.insert(j + 1, moved)
open(p, "w").write("\n".join(lines))
PY

run() {   # run DOMAIN NAME -> the classes of the causal model, sorted
  local ws="$T/$2"; mkdir -p "$ws"
  cp "$LIB/modules/turtle/test/fixtures/corpus/street-office/tangible_model.ttl" "$ws/"
  "$HERE/pipeline.sh" init "$ws" --domain "$1" >/dev/null
  "$HERE/pipeline.sh" structural "$ws" >/dev/null 2>&1
  "$HERE/pipeline.sh" causal "$ws" >/dev/null 2>&1
  grep -v '^$' "$ws/generated/causal_model.ttl" | sort
}
run "$DOMAIN" listed  > "$T/listed.txt"
run "$T/swapped" swapped > "$T/swapped.txt"
grep -q '^<urn:threatclass:E.D.SPES.6:' "$T/swapped.txt" || fail "the blocked-exit threat is lost when its rule is listed first"
cmp -s "$T/listed.txt" "$T/swapped.txt" || fail "the causal model depends on the order of the rules"
echo "ok   the causal model does not depend on the order of the rules"
