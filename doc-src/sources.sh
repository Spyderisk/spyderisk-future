#!/usr/bin/env bash
#
# Print the path of every Haskell source file that the API documentation
# covers, one per line.
#
# The list is derived from spyderisk.cabal, not from the filesystem: a module
# is documented exactly when the build knows about it.  Adding a module to
# `exposed-modules` or `other-modules` therefore adds it to the documentation
# automatically, and a source file that no component builds is silently
# excluded rather than breaking the doc build.
#
# The `main-is` entry points (Main.hs, Run.hs, Spec.hs, Bench.hs, Examples.hs)
# are excluded by construction: they all declare `module Main`, and Haddock
# cannot place four modules of the same name in one tree.  They are described
# in doc-src/prologue.md instead.
set -euo pipefail
cd "$(dirname "$0")/.."

mapfile -t modules < <(
  sed -E 's/^[[:space:]]*(exposed-modules|other-modules)[[:space:]]*:/ /' spyderisk.cabal \
    | grep -oE '^[[:space:]]*,?[[:space:]]*[A-Z][A-Za-z0-9_.]*[[:space:]]*$' \
    | tr -d ' ,' | sort -u
)

# Where a module's file may be: each component's source tree, and the test
# trees of the modules that have one.
dirs=(modules/core/src modules/core/test modules/testkit/src
      modules/turtle/src modules/turtle/test
      modules/loader/src modules/loader/test)

status=0
for m in "${modules[@]}"; do
  p="${m//.//}"
  found=""
  for d in "${dirs[@]}"; do
    if [ -f "$d/$p.hs" ]; then found="$d/$p.hs"; break; fi
  done
  if [ -n "$found" ]; then
    echo "$found"
  else
    echo "doc-src/sources.sh: spyderisk.cabal names module '$m', but no file" \
         "$p.hs exists under ${dirs[*]}" >&2
    status=1
  fi
done
exit $status
