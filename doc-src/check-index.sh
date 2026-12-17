#!/usr/bin/env bash
#
# The title page (doc-src/prologue.md) is written by hand, so it is the one
# part of the documentation that can fall behind the code.  This check closes
# that gap: every module the documentation covers must be named on the title
# page, and every module named on the title page must exist.
#
# Run by `make doc`.  A new module therefore cannot be silently unreachable
# from the front page.
set -euo pipefail
cd "$(dirname "$0")/.."

prologue=doc-src/prologue.md
status=0

# modules/core/src/Lib/Cat.hs -> Lib.Cat
paths_to_modules() {
  sed -E 's#^modules/[a-z]+/(src|test)/##; s#\.hs$##; s#/#.#g'
}

mapfile -t documented < <(./doc-src/sources.sh | paths_to_modules | sort)

for m in "${documented[@]}"; do
  if ! grep -qF "\"$m\"" "$prologue"; then
    echo "check-index: module $m is documented but not linked from $prologue" >&2
    status=1
  fi
done

# The reverse direction: a module link on the title page that no longer names
# a real module renders as plain text, which is easy to miss by eye.
mapfile -t linked < <(grep -oE '"[A-Z][A-Za-z0-9_.]*"' "$prologue" | tr -d '"' | sort -u)

for m in "${linked[@]}"; do
  if ! printf '%s\n' "${documented[@]}" | grep -qx "$m"; then
    echo "check-index: $prologue links to $m, which is not a documented module" >&2
    status=1
  fi
done

[ $status -eq 0 ] && echo "check-index: ${#documented[@]} modules, all linked from the title page"
exit $status
