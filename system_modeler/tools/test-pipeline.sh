#!/usr/bin/env bash
# The Haskell engine through pipeline.sh, and the refusals around it.  Needs
# cabal and no Fuseki.
#
#   1. `all --engine haskell` writes the three files and a result
#   2. a domain whose manifest names no Haskell file is refused, by name
#   3. an unknown engine is refused
#   4. a change to the causal part of the domain model leaves the structural
#      step runnable, and the causal step refuses
#   5. a change to the structural part refuses both
#   6. the structural step reads the structural part only
#   7. the Haskell structural step runs with the causal Haskell file unreadable
#   8. a workspace with populations.txt gives the same answers whether the causal
#      model was written by the Haskell engine or (here, a recorded file) by the
#      SPARQL one
#   9. the likelihood step refuses a workspace that has not been annotated, and
#      one whose annotations are older than populations.txt
#  10. populations.txt is required: annotate and likelihood refuse its absence
#  12. the populations, the priors and the result are parameters: two runs of one
#      workspace with different files give different answers and overwrite nothing
#  11. an empty populations.txt gives the answers of a run that reads no
#      annotations, on the bundled (singleton) model
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
fail() { echo "test-pipeline: FAIL: $*" >&2; exit 1; }

ws="$T/ws"; mkdir -p "$ws"
cp "$HERE/examples/workspaces/doors/tangible_model.ttl" "$HERE/examples/workspaces/doors/priors.txt" \
   "$HERE/examples/workspaces/doors/populations.txt" "$ws/"
"$HERE/pipeline.sh" init "$ws" --domain "$HERE/examples/domains/base_model_1.8" >/dev/null

"$HERE/pipeline.sh" all "$ws" --engine haskell >/dev/null 2>&1 || fail "all --engine haskell"
for f in structural_model.ttl causal_model.ttl result.txt; do
  [ -s "$ws/generated/$f" ] || fail "generated/$f is missing"
done
echo "ok   1 all --engine haskell"

cp -r "$HERE/examples/domains/base_model_1.8" "$T/dom"
sed -i '/^haskell /d' "$T/dom/manifest.txt"
ws2="$T/ws2"; mkdir -p "$ws2"; cp "$ws/tangible_model.ttl" "$ws2/"
"$HERE/pipeline.sh" init "$ws2" --domain "$T/dom" >/dev/null
out="$("$HERE/pipeline.sh" structural "$ws2" --engine haskell 2>&1 || true)"
grep -q "has no 'haskell" <<<"$out" || fail "a domain without a Haskell file was accepted"
echo "ok   2 a domain with no Haskell file is refused"

out="$("$HERE/pipeline.sh" all "$ws" --engine prolog 2>&1 || true)"
grep -q "fuseki or haskell" <<<"$out" || fail "an unknown engine was accepted"
echo "ok   3 an unknown engine is refused"

# A copy of the domain with a comment added to one part: enough to change its fingerprint.
changed() {   # changed PART FILE  ->  a workspace linked to the domain, then the file edited
  local d="$T/dom-$1"; rm -rf "$d"; cp -r "$HERE/examples/domains/base_model_1.8" "$d"
  local w="$T/ws-$1"; rm -rf "$w"; mkdir -p "$w"; cp "$ws/tangible_model.ttl" "$ws/priors.txt" "$ws/populations.txt" "$w/"
  "$HERE/pipeline.sh" init "$w" --domain "$d" >/dev/null
  mkdir -p "$w/generated"; cp "$ws/generated/structural_model.ttl" "$w/generated/"
  echo "# edited" >> "$d/$2"
}

changed causal causal_domain_model.ttl
"$HERE/pipeline.sh" structural "$T/ws-causal" --engine haskell >/dev/null 2>&1 \
  || fail "the structural step refused after only the causal part changed"
out="$("$HERE/pipeline.sh" causal "$T/ws-causal" --engine haskell 2>&1 || true)"
grep -q "the causal part of its domain model .* has changed" <<<"$out" || fail "the causal step ran on a changed causal part"
echo "ok   4 a causal change leaves the structural step runnable"

changed structural structural_domain_model.ttl
out="$("$HERE/pipeline.sh" structural "$T/ws-structural" --engine haskell 2>&1 || true)"
grep -q "the structural part of its domain model .* has changed" <<<"$out" || fail "the structural step ran on a changed structural part"
out="$("$HERE/pipeline.sh" causal "$T/ws-structural" --engine haskell 2>&1 || true)"
grep -q "the structural part of its domain model .* has changed" <<<"$out" || fail "the causal step ran on a changed structural part"
echo "ok   5 a structural change refuses both steps"

models="$(python3 "$HERE/tools/domain.py" models "$ws" structural)"
[ "$(wc -l <<<"$models")" -eq 1 ] && grep -q structural_domain_model.ttl <<<"$models" \
  || fail "the structural step reads more than the structural part: $models"
[ "$(python3 "$HERE/tools/domain.py" models "$ws" causal | wc -l)" -eq 2 ] || fail "the causal step does not read both parts"
echo "ok   6 the structural step reads the structural part only"

# The Haskell engine's structural step must not read the causal tables: break them
# before the workspace is linked, and it still runs.
d7="$T/dom-7"; cp -r "$HERE/examples/domains/base_model_1.8" "$d7"
echo "this is not Haskell" > "$d7/haskell/causal.hs"
w7="$T/ws-7"; mkdir -p "$w7"; cp "$ws/tangible_model.ttl" "$w7/"
"$HERE/pipeline.sh" init "$w7" --domain "$d7" >/dev/null
"$HERE/pipeline.sh" structural "$w7" --engine haskell >/dev/null 2>&1 \
  || fail "the Haskell structural step needed the causal tables"
[ -s "$w7/generated/structural_model.ttl" ] || fail "no structural model was written"
cmp -s "$w7/generated/structural_model.ttl" "$ws/generated/structural_model.ttl" \
  || fail "the structural model differs when the causal tables are absent"
echo "ok   7 the Haskell structural step runs without the causal tables"

# 8-9. A populated workspace.  The SPARQL engine needs Fuseki, so its causal model
# is the one recorded beside the corpus model; the annotate step does not know the
# difference, which is what is being tested.
C="$HERE/../modules/turtle/test/fixtures/corpus/many-offices"
mk() {   # mk NAME -> a workspace for the many-offices model
  local w="$T/$1"; mkdir -p "$w"; cp "$C/tangible_model.ttl" "$C/populations.txt" "$w/"
  printf 'spyderisk-priors 1\nscale      likelihood ordinal5\nprior      default LMedium\nprior      class Street-OccupantTW LVeryHigh\n' > "$w/priors.txt"
  "$HERE/pipeline.sh" init "$w" --domain "$HERE/examples/domains/base_model_1.8" >/dev/null
}
dist() { awk '/^[A-Za-z<].* (LNegligible|LLow|LMedium|LHigh|LVeryHigh)$/ {print $NF}' "$1/generated/result.txt" | sort | uniq -c; }
mk pop-h; mk pop-s
"$HERE/pipeline.sh" all "$T/pop-h" --engine haskell >/dev/null 2>&1 || fail "all --engine haskell on a populated workspace"
[ -s "$T/pop-h/generated/causal_annotations.txt" ] || fail "no annotations were written"
mkdir -p "$T/pop-s/generated"
cp "$C/fuseki-structural.ttl" "$T/pop-s/generated/structural_model.ttl"
cp "$C/fuseki-causal.ttl" "$T/pop-s/generated/causal_model.ttl"
"$HERE/pipeline.sh" annotate "$T/pop-s" >/dev/null 2>&1 || fail "annotate on the SPARQL engine's model"
"$HERE/pipeline.sh" likelihood "$T/pop-s" >/dev/null 2>&1 || fail "likelihood on the SPARQL engine's model"
[ "$(dist "$T/pop-h")" = "$(dist "$T/pop-s")" ] || fail "the two engines' models give different answers"
echo "ok   8 a populated workspace gives the same answers on either engine's model"

rm "$T/pop-s/generated/causal_annotations.txt"
out="$("$HERE/pipeline.sh" likelihood "$T/pop-s" 2>&1 || true)"
grep -q "causal_annotations.txt not found" <<<"$out" || fail "an unannotated populated workspace was accepted"
"$HERE/pipeline.sh" annotate "$T/pop-s" >/dev/null 2>&1
sleep 1; touch "$T/pop-s/populations.txt"
out="$("$HERE/pipeline.sh" likelihood "$T/pop-s" 2>&1 || true)"
grep -q "is older than populations.txt" <<<"$out" || fail "stale annotations were accepted"
echo "ok   9 the likelihood step refuses missing and stale annotations"

# 10. populations.txt is required.
w10="$T/ws-10"; mkdir -p "$w10"
cp "$ws/tangible_model.ttl" "$ws/priors.txt" "$w10/"
"$HERE/pipeline.sh" init "$w10" --domain "$HERE/examples/domains/base_model_1.8" >/dev/null
mkdir -p "$w10/generated"; cp "$ws/generated/structural_model.ttl" "$ws/generated/causal_model.ttl" "$w10/generated/"
out="$("$HERE/pipeline.sh" annotate "$w10" 2>&1 || true)"
grep -q "populations.txt not found" <<<"$out" || fail "annotate ran without populations.txt"
out="$("$HERE/pipeline.sh" likelihood "$w10" 2>&1 || true)"
grep -q "populations.txt not found" <<<"$out" || fail "likelihood ran without populations.txt"
echo "ok  10 populations.txt is required"

# 11. An empty populations.txt, on the all-singleton bundled model, is the run
# that reads no annotations.
run="$(cd "$HERE/.." && cabal list-bin spyderisk-run)"
models=(); while IFS= read -r m; do models+=(--read-domain "$m"); done \
  < <(python3 "$HERE/tools/domain.py" models "$ws" likelihood)
diff <(grep -v '^model=' "$ws/generated/result.txt") \
     <("$run" --read-causal "$ws/generated/causal_model.ttl" "${models[@]}" --read-priors "$ws/priors.txt" \
         --impl ordinal --algorithm kleene 2>/dev/null | grep -v '^model=') >/dev/null \
  || fail "an empty populations.txt changed the answers"
echo "ok  11 an empty populations.txt changes nothing on the bundled model"

# 12. One tangible model, two populations and two priors.  The three offices of
# the default populations.txt become five, and the priors change; each run keeps
# its own annotations and its own result.
w="$T/pop-h"
printf 'spyderisk-populations 1\npopulation Office 5\npopulation Street-Office 5\narity Street-Office-from-Street ManyToOne\n' > "$w/populations-five.txt"
printf 'spyderisk-priors 1\nscale      likelihood ordinal5\nprior      default LHigh\n' > "$w/priors-high.txt"
cp "$w/generated/result.txt" "$T/result-default.txt"
"$HERE/pipeline.sh" annotate "$w" --populations populations-five.txt >/dev/null 2>&1 || fail "annotate with --populations"
[ -s "$w/generated/causal_annotations.populations-five.txt" ] || fail "the annotations did not follow the populations file"
grep -q '^population Office-Fire 5$' "$w/generated/causal_annotations.populations-five.txt" || fail "the five-office populations were not used"
grep -q '^population Office-Fire 3$' "$w/generated/causal_annotations.txt" || fail "the default annotations were overwritten"
"$HERE/pipeline.sh" likelihood "$w" --populations populations-five.txt --priors priors-high.txt \
  --result generated/result-five-high.txt >/dev/null 2>&1 || fail "likelihood with --populations --priors --result"
[ -s "$w/generated/result-five-high.txt" ] || fail "the result was not written where it was asked"
cmp -s "$w/generated/result.txt" "$T/result-default.txt" || fail "the default result was overwritten"
cmp -s "$w/generated/result-five-high.txt" "$w/generated/result.txt" && fail "the two runs gave the same answers"
echo "ok  12 populations, priors and result are parameters, and runs do not overwrite one another"
