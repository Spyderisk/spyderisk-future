#!/usr/bin/env bash
#
# The layering is the point of the module split, and a taxonomy with no check
# rots.  This is the check: one rule per arrow that must not exist.
#
#   Math.*                  general mathematics; knows nothing about Spyderisk
#   Spyderisk.Vocab.*       what a model may say; Model and Infer both read
#   Spyderisk.Model.*       the modelling layer
#   Spyderisk.Likelihood.*  the likelihood model: the PARAMETER of inference
#                             .API    what the solvers see of it
#                             .Impl   the implementations shipped here
#                             .Input  how a user states values at the choice
#   Spyderisk.Infer.*       the solvers, written over Likelihood.API
#
# The direction is: Model and Infer both read Vocab and neither reads the
# other; Infer reads Likelihood.API but never Likelihood.Impl, because an
# algorithm must not know which implementation it is running; and Likelihood
# reads neither Model nor Infer, because a parameter does not depend on what it
# parameterises.
#
# A rule that scans nothing passes, and a rule that passes for that reason is
# not a check.  So a namespace with no modules under it is an error here, not a
# silently vacuous rule: a mistyped layer name fails loudly.
#
# Run by `make test`.
set -euo pipefail
cd "$(dirname "$0")/.."

# The tree to check.  Overridden by check-layers-selftest.sh, which runs this
# against a planted copy to prove each rule still fires.
SRC=${SRC_ROOT:-modules/core/src}

status=0
rules=0
scanned=0

# forbid <importer prefix> <forbidden imported prefix> [allowed importer modules...]
#
# Scans <core source>/<from>/**.hs AND <core source>/<from>.hs -- the module that names a
# namespace sits beside the directory, not inside it, and is part of the layer.
forbid() {
  local from="$1" to="$2"; shift 2
  local from_path="$SRC/${from//.//}"
  local -a roots=()

  [ -d "$from_path" ]    && roots+=("$from_path")
  [ -f "$from_path.hs" ] && roots+=("$from_path.hs")

  if [ ${#roots[@]} -eq 0 ]; then
    echo "check-layers: no modules under ${from}.* -- rule would pass vacuously" >&2
    status=1
    return 0
  fi

  scanned=$(( scanned + $(find "${roots[@]}" -name '*.hs' | wc -l) ))
  rules=$(( rules + 1 ))

  local hits
  hits=$(grep -rn --include='*.hs' -E "^import +(qualified +)?${to//./\\.}\b" \
           "${roots[@]}" 2>/dev/null || true)

  local except
  for except in "$@"; do
    hits=$(printf '%s\n' "$hits" | grep -v "^$SRC/${except//.//}\.hs:" || true)
  done

  if [ -n "$hits" ]; then
    echo "check-layers: ${from}.* must not import ${to}.*" >&2
    printf '%s\n' "$hits" | sed 's/^/  /' >&2
    status=1
  fi
}

forbid Math                Spyderisk

forbid Spyderisk.Vocab     Spyderisk.Model
forbid Spyderisk.Vocab     Spyderisk.Likelihood
forbid Spyderisk.Vocab     Spyderisk.Infer

forbid Spyderisk.Model     Spyderisk.Likelihood
forbid Spyderisk.Model     Spyderisk.Infer

# A parameter does not depend on what it parameterises.  No exceptions.
#
# .Input is the one place Likelihood reads the modelling layer, and it is by
# design: an input method is keyed by model classes, so it names Nid 'System
# and reads a SystemModel.  .API and .Impl may not.
forbid Spyderisk.Likelihood.API  Spyderisk.Model
forbid Spyderisk.Likelihood.Impl Spyderisk.Model
forbid Spyderisk.Likelihood      Spyderisk.Infer

# An algorithm must not know which implementation it is running.  No
# exceptions.
forbid Spyderisk.Infer     Spyderisk.Likelihood.Impl

# Only the lift from a causal model, and the entry point that takes one, read
# the modelling layer.
forbid Spyderisk.Infer     Spyderisk.Model \
       Spyderisk.Infer.Solver.Translate \
       Spyderisk.Infer

# Nothing may import the catalogue: it is the one module that names both
# layers, and a module nothing depends on cannot carry a dependency into one.
for f in $(find "$SRC" -name '*.hs' ! -path "$SRC/Spyderisk/Catalogue.hs"); do
  if grep -qE '^import +(qualified +)?Spyderisk\.Catalogue\b' "$f"; then
    echo "check-layers: nothing may import Spyderisk.Catalogue: $f" >&2
    status=1
  fi
done

# The same device, for the same reason.  Spyderisk.Exchange.* is the file
# format: it names the modelling layer (a causal model), the input methods
# (priors and populations) and the inference layer (what a run takes), because
# a boundary has to name both sides of itself.  A namespace nothing depends on
# can do that without carrying any of it into anything.  The executables and
# the specification suite live outside the core source and import it freely.
# The module that names the namespace sits BESIDE the directory, so it must be
# excluded by name as well -- the same shape of blindness LP'-3 records.
for f in $(find "$SRC" -name '*.hs' \
             ! -path "$SRC/Spyderisk/Exchange/*" \
             ! -path "$SRC/Spyderisk/Exchange.hs"); do
  if grep -qE '^import +(qualified +)?Spyderisk\.Exchange\b' "$f"; then
    echo "check-layers: nothing may import Spyderisk.Exchange: $f" >&2
    status=1
  fi
done

if [ $status -eq 0 ]; then
  echo "check-layers: the import direction holds ($rules rules, $scanned module scans)"
fi
exit $status
