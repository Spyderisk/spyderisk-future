#!/usr/bin/env bash
# From a tangible model to likelihoods, one step at a time.
#
#   pipeline.sh init       WORKSPACE --domain DIR   link a workspace to a domain model
#   pipeline.sh structural WORKSPACE [--engine E]
#                                       tangible_model.ttl             -> generated/structural_model.ttl
#   pipeline.sh causal     WORKSPACE [--engine E]
#                                       generated/structural_model.ttl -> generated/causal_model.ttl
#   pipeline.sh annotate   WORKSPACE [--populations F]
#                                       generated/structural_model.ttl + populations.txt
#                                         + generated/causal_model.ttl
#                                         -> generated/causal_annotations.txt
#   pipeline.sh likelihood WORKSPACE [--impl I] [--algorithm A]
#                                    [--populations F] [--priors F] [--result F]
#                                       generated/causal_model.ttl + priors.txt
#                                         + generated/causal_annotations.txt
#                                         -> generated/result.txt
#   pipeline.sh all        WORKSPACE [--engine E] [--impl I] [--algorithm A]
#                                    [--populations F] [--priors F] [--result F]
#                                       the four steps in order
#
# The engine runs the generation steps: `fuseki` (the default) runs the domain's
# SPARQL rules on a Fuseki server; `haskell` runs the same domain model as the
# Haskell tables its manifest names, with no server and no Python environment.
# Both write the same files: the structural model is the tangible model plus
# what the domain's structural rules derive, and the causal model is what the
# causal rules generate from it, an asset's properties included.  They are two
# implementations of one domain model, so the output of either step may be read
# by the other engine.
#
# The annotate step gives the causal model its populations and arities.  The
# tangible model says how many instances an asset class stands for only as a bit
# (Singleton or NonSingleton), and the generated causal model carries that bit
# and no arity at all.  populations.txt, in the workspace, is therefore
# required: it states a count for each asset class and an arity for each
# relation, and a file that states nothing says every asset class is a
# singleton.  A NonSingleton class must be named.  The step derives from it a
# population for every class and an arity for every edge of the causal model,
# whichever engine wrote that model, and writes them to a file of their own,
# which the likelihood step reads.  The derivation always runs the Haskell
# tables of the domain (its manifest must name them), whatever the engine of the
# generation steps.
#
# One tangible model can be run with several populations and several priors:
# --populations and --priors name the files (default populations.txt and
# priors.txt, in the workspace; a relative name is relative to the workspace),
# and --result where the answers go (default generated/result.txt).  The
# annotations follow the populations file: populations.txt gives
# generated/causal_annotations.txt, and any other NAME.txt gives
# generated/causal_annotations.NAME.txt, so runs with different populations do
# not overwrite one another.  The priors are stated on a likelihood scale and the
# populations are counts; which scale a run reads them at is --impl, so a run at
# another implementation uses a priors file stated on that implementation's scale.
#
# Who owns what:
#   software         tools/ (including core/core_model.ttl), the calculator
#   domain modeler   a domain folder: manifest.txt, the structural and causal parts
#                    of the domain model, generation_rules/
#   system modeler   a workspace: tangible_model.ttl, populations.txt and
#                    priors.txt (inputs),
#                    workspace.txt (the link to its domain folder), and
#                    generated/, which holds everything this script writes
#
# A workspace is used with the version of its domain folder it was linked to; a
# step refuses to run if what it depends on has changed since.  The domain model
# is in two parts, structural and causal: the structural step depends on the
# structural part only, the causal step on both, so a change to the causal part
# leaves the structural model valid.  See examples/.
#
# Needs Java 21 and cabal.  The first run creates tools/.venv, downloads Fuseki
# into tools/fuseki/ (checksummed), and starts it on :3030 if nothing is
# listening there; a server it started is stopped again at exit.
set -euo pipefail

HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
TOOLS="$HERE/tools"
LIB="$(cd "$HERE/.." && pwd)"                 # the cabal project

usage() { sed -n '2,/^# Who owns/p' "${BASH_SOURCE[0]}" | sed '$d; s/^# \{0,1\}//' >&2; exit 2; }
die() { echo "pipeline.sh: $*" >&2; exit 1; }

[ $# -ge 2 ] || usage
CMD="$1"; WS_ARG="$2"; shift 2
IMPL=ordinal ALGORITHM=kleene DOMAIN_ARG="" ENGINE=fuseki
POPULATIONS_ARG=populations.txt PRIORS_ARG=priors.txt RESULT_ARG=generated/result.txt
while [ $# -gt 0 ]; do
  case "$1" in
    --impl)      IMPL="${2:?--impl needs a value}"; shift 2 ;;
    --algorithm) ALGORITHM="${2:?--algorithm needs a value}"; shift 2 ;;
    --domain)    DOMAIN_ARG="${2:?--domain needs a value}"; shift 2 ;;
    --engine)    ENGINE="${2:?--engine needs a value}"; shift 2 ;;
    --populations) POPULATIONS_ARG="${2:?--populations needs a value}"; shift 2 ;;
    --priors)    PRIORS_ARG="${2:?--priors needs a value}"; shift 2 ;;
    --result)    RESULT_ARG="${2:?--result needs a value}"; shift 2 ;;
    *) usage ;;
  esac
done
case "$ENGINE" in fuseki|haskell) ;; *) die "--engine is fuseki or haskell, not $ENGINE" ;; esac
if [ -n "$DOMAIN_ARG" ] && [ "$CMD" != init ]; then
  die "--domain is given once, to init; a workspace stays with the domain model it was linked to"
fi

mkdir -p "$WS_ARG"
WS="$(cd "$WS_ARG" && pwd)"
GEN="$WS/generated"
resolve() { case "$1" in /*) printf '%s\n' "$1" ;; *) printf '%s\n' "$WS/$1" ;; esac; }
POPULATIONS="$(resolve "$POPULATIONS_ARG")"
PRIORS="$(resolve "$PRIORS_ARG")"
RESULT="$(resolve "$RESULT_ARG")"
pop_base="$(basename "$POPULATIONS" .txt)"
if [ "$pop_base" = populations ]; then ANNOTATIONS="$GEN/causal_annotations.txt"
else ANNOTATIONS="$GEN/causal_annotations.$pop_base.txt"; fi

python_env() {
  if [ ! -x "$TOOLS/.venv/bin/python" ]; then
    echo "== creating $TOOLS/.venv"
    python3 -m venv "$TOOLS/.venv"
    "$TOOLS/.venv/bin/pip" install -q -r "$TOOLS/requirements.txt"
  fi
  PY="$TOOLS/.venv/bin/python"
}

need() {   # need FILE STEP-THAT-WRITES-IT
  [ -f "$1" ] || die "${1#"$WS"/} not found${2:+; run '$0 $2 $WS_ARG' first}"
}

FUSEKI_PID=""
ensure_fuseki() {
  local ping=http://localhost:3030/$/ping
  curl -sf "$ping" >/dev/null && return
  "$TOOLS/fuseki/setup_fuseki.sh"
  local dir; dir="$(echo "$TOOLS"/fuseki/apache-jena-fuseki-*)"
  mkdir -p "$TOOLS/fuseki/run"
  FUSEKI_BASE="$TOOLS/fuseki/run" "$dir/fuseki-server" --mem --update --port 3030 \
    /spyderisk_v1.4 > "$TOOLS/fuseki/fuseki.log" 2>&1 &
  FUSEKI_PID=$!
  trap '[ -z "$FUSEKI_PID" ] || kill "$FUSEKI_PID" 2>/dev/null || true' EXIT
  for _ in $(seq 60); do curl -sf "$ping" >/dev/null && return; sleep 0.5; done
  die "Fuseki did not start; see tools/fuseki/fuseki.log"
}

# domain.py uses the standard library only, so it needs no environment.
# domain_of STAGE: the domain folder, if the parts STAGE depends on are unchanged.
domain_of() { DOMAIN="$(python3 "$TOOLS/domain.py" check "$WS" "$1")"; }

# The Haskell engine: the domain's tables from its manifest, the generator built
# by cabal.
haskell_generate() {   # haskell_generate STEP IN OUT
  local hs=() run f
  while IFS= read -r f; do hs+=("$f"); done < <(python3 "$TOOLS/domain.py" haskell "$WS" "$1")
  [ "${#hs[@]}" -gt 0 ] || die "no Haskell tables for the $1 step"
  ( cd "$LIB" && cabal build -v0 spyderisk-generate )
  run="$(cd "$LIB" && cabal list-bin spyderisk-generate)"
  "$run" "$1" "${hs[@]}" "$2" "$3"
}

step_structural() {
  need "$WS/tangible_model.ttl"
  domain_of structural; mkdir -p "$GEN"
  echo "== structural ($ENGINE): tangible model -> structural model"
  case "$ENGINE" in
    fuseki)  python_env; ensure_fuseki
             "$PY" "$TOOLS/generate.py" structural --domain "$DOMAIN" \
               --in "$WS/tangible_model.ttl" --out "$GEN/structural_model.ttl" ;;
    haskell) haskell_generate structural "$WS/tangible_model.ttl" "$GEN/structural_model.ttl" ;;
  esac
}

step_causal() {
  need "$GEN/structural_model.ttl" structural
  domain_of causal
  echo "== causal ($ENGINE): structural model -> causal model"
  case "$ENGINE" in
    fuseki)  python_env; ensure_fuseki
             "$PY" "$TOOLS/generate.py" causal --domain "$DOMAIN" \
               --in "$GEN/structural_model.ttl" --out "$GEN/causal_model.ttl" ;;
    haskell) haskell_generate causal "$GEN/structural_model.ttl" "$GEN/causal_model.ttl" ;;
  esac
}

step_annotate() {
  need "$GEN/structural_model.ttl" structural
  need "$GEN/causal_model.ttl" causal
  [ -f "$POPULATIONS" ] || die "${POPULATIONS#"$WS"/} not found; it states how many instances each asset class stands for, and a file with only the line 'spyderisk-populations 1' says every class is a singleton"
  domain_of annotate
  echo "== annotate: ${POPULATIONS#"$WS"/} -> populations and arities of the causal model"
  local hs=() models=() f
  while IFS= read -r f; do hs+=("$f"); done < <(python3 "$TOOLS/domain.py" haskell "$WS" annotate)
  [ "${#hs[@]}" -eq 2 ] || die "no Haskell tables for the annotate step"
  while IFS= read -r f; do models+=("$f"); done < <(python3 "$TOOLS/domain.py" models "$WS" annotate)
  ( cd "$LIB" && cabal build -v0 spyderisk-generate )
  local run; run="$(cd "$LIB" && cabal list-bin spyderisk-generate)"
  "$run" annotate "${hs[0]}" "${hs[1]}" "$GEN/structural_model.ttl" "$POPULATIONS" \
         "$GEN/causal_model.ttl" "$ANNOTATIONS" "${models[@]}"
}

step_likelihood() {
  need "$GEN/causal_model.ttl" causal
  need "$PRIORS"
  need "$POPULATIONS"
  need "$ANNOTATIONS" annotate
  [ "$ANNOTATIONS" -nt "$POPULATIONS" ] && [ "$ANNOTATIONS" -nt "$GEN/causal_model.ttl" ] \
    || die "${ANNOTATIONS#"$WS"/} is older than ${POPULATIONS#"$WS"/} or the causal model; run '$0 annotate $WS_ARG --populations $POPULATIONS_ARG'"
  domain_of likelihood
  echo "== likelihood: calculating (impl=$IMPL algorithm=$ALGORITHM)"
  ( cd "$LIB" && cabal build -v0 spyderisk-run )
  local run; run="$(cd "$LIB" && cabal list-bin spyderisk-run)"
  local models=() m
  mkdir -p "$(dirname "$RESULT")"
  while IFS= read -r m; do models+=(--read-domain "$m"); done \
    < <(python3 "$TOOLS/domain.py" models "$WS" likelihood)
  "$run" --read-causal "$GEN/causal_model.ttl" "${models[@]}" \
         --read-priors "$PRIORS" \
         --read-annotations "$ANNOTATIONS" \
         --impl "$IMPL" --algorithm "$ALGORITHM" | tee "$RESULT"
  echo "== result written to $RESULT"
}

case "$CMD" in
  init)       [ -n "$DOMAIN_ARG" ] || die "init needs --domain DIR"
              python3 "$TOOLS/domain.py" init "$WS" --domain "$DOMAIN_ARG" ;;
  structural) step_structural ;;
  causal)     step_causal ;;
  annotate)   step_annotate ;;
  likelihood) step_likelihood ;;
  all)        step_structural; step_causal; step_annotate; step_likelihood ;;
  *)          usage ;;
esac
