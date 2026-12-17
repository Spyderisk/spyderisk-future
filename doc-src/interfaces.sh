#!/usr/bin/env bash
#
# Print --read-interface arguments for the GHC boot libraries, so that types
# from base and containers appearing in our signatures link to their Hackage
# documentation instead of rendering as plain text.
#
# A library whose interface file cannot be found is skipped without comment:
# the documentation still builds, those identifiers simply do not link.
set -euo pipefail

libdir=$(ghc --print-libdir)                      # .../ghc-X.Y.Z/lib
ghcver=$(ghc --numeric-version)
htmldir="$libdir/../../../share/doc/ghc-$ghcver/html/libraries"

[ -d "$htmldir" ] || exit 0

for pkg in base containers array deepseq text bytestring; do
  # Directory names carry a version and a hash: base-4.20.2.0-9cd7
  for dir in "$htmldir/$pkg"-[0-9]*; do
    [ -d "$dir" ] || continue
    iface="$dir/$pkg.haddock"
    [ -f "$iface" ] || continue
    # base-4.20.2.0-9cd7 -> base-4.20.2.0
    pkgid=$(basename "$dir" | sed -E 's/-[^-]+$//')
    echo "--read-interface=https://hackage.haskell.org/package/$pkgid/docs,$iface"
    break
  done
done
