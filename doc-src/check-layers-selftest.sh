#!/usr/bin/env bash
#
# check-layers.sh reports "the import direction holds".  This is what says that
# sentence means anything.
#
# A layering rule can stop matching without anyone noticing -- a renamed
# namespace, a stale exception, a module the path glob does not reach -- and
# the symptom is silence: the check goes on reporting that the direction holds.
#
# So: copy the tree, plant one forbidden import per rule, and require that the
# rule catches it.  A rule that no longer fires fails the build here.
#
# Nothing under modules/core/src is touched: the planting happens in a temporary copy, and
# check-layers.sh reads $SRC_ROOT.
#
# Run by `make test`, after check-layers.sh itself.
set -euo pipefail
cd "$(dirname "$0")/.."

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

pass=0
fail=0

# probe <module file, relative to src/> <import to plant> <rule text expected>
probe() {
  local file="$1" line="$2" want="$3"

  rm -rf "$tmp/src"
  cp -r modules/core/src "$tmp/src"
  printf '%s\n' "$line" >> "$tmp/src/$file"

  # check-layers.sh exits non-zero on a violation, which is what we want it to
  # do, so capture before matching: under `pipefail` a pipeline through grep
  # would report the checker's exit status and never the match.
  local out
  out=$(SRC_ROOT="$tmp/src" ./doc-src/check-layers.sh 2>&1 || true)

  if printf '%s\n' "$out" | grep -qF "$want"; then
    pass=$((pass + 1))
  else
    echo "check-layers-selftest: rule did not fire: $want" >&2
    echo "  planted in src/$file: $line" >&2
    fail=$((fail + 1))
  fi
}

probe Math/Set.hs                            "import Spyderisk.Model.Core ()" \
      "Math.* must not import Spyderisk.*"
probe Spyderisk/Vocab/Cardinality.hs         "import Spyderisk.Model.Core ()" \
      "Spyderisk.Vocab.* must not import Spyderisk.Model.*"
probe Spyderisk/Vocab/Population.hs          "import Spyderisk.Likelihood.API ()" \
      "Spyderisk.Vocab.* must not import Spyderisk.Likelihood.*"
probe Spyderisk/Vocab/Cardinality.hs         "import Spyderisk.Infer ()" \
      "Spyderisk.Vocab.* must not import Spyderisk.Infer.*"
probe Spyderisk/Model/Core.hs                "import Spyderisk.Likelihood.API ()" \
      "Spyderisk.Model.* must not import Spyderisk.Likelihood.*"
probe Spyderisk/Model/Core.hs                "import Spyderisk.Infer ()" \
      "Spyderisk.Model.* must not import Spyderisk.Infer.*"
probe Spyderisk/Likelihood/API/Gate.hs       "import Spyderisk.Model.Core ()" \
      "Spyderisk.Likelihood.API.* must not import Spyderisk.Model.*"
probe Spyderisk/Likelihood/Impl/Value/Triple.hs "import Spyderisk.Model.Core ()" \
      "Spyderisk.Likelihood.Impl.* must not import Spyderisk.Model.*"
probe Spyderisk/Likelihood/API/Gate.hs       "import Spyderisk.Infer ()" \
      "Spyderisk.Likelihood.* must not import Spyderisk.Infer.*"
probe Spyderisk/Infer/Solver/Network.hs      "import Spyderisk.Likelihood.Impl.Carrier.Table ()" \
      "Spyderisk.Infer.* must not import Spyderisk.Likelihood.Impl.*"
probe Spyderisk/Infer/Solver/Network.hs      "import Spyderisk.Model.Core ()" \
      "Spyderisk.Infer.* must not import Spyderisk.Model.*"
probe Spyderisk/Infer/Solver/Network.hs      "import Spyderisk.Catalogue ()" \
      "nothing may import Spyderisk.Catalogue"
probe Spyderisk/Infer/Solver/Network.hs      "import Spyderisk.Exchange.Model ()" \
      "nothing may import Spyderisk.Exchange"

# The module beside the directory is the case the check was once blind to, and
# the only one where the rule and the planting site disagree about shape.
probe Spyderisk/Infer.hs                     "import Spyderisk.Likelihood.Impl.Carrier.Table ()" \
      "Spyderisk.Infer.* must not import Spyderisk.Likelihood.Impl.*"

if [ $fail -eq 0 ]; then
  echo "check-layers-selftest: all $pass rules fire when violated"
else
  echo "check-layers-selftest: $fail of $((pass + fail)) rules did not fire" >&2
  exit 1
fi
