#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")" && pwd)"
SRC="$(cd "${1:?usage: bash lean/native3/check.sh /path/to/checkout}" && pwd)"
test -f "$SRC/.lake/build/lib/lean/StrongCauchy.olean" || {
  echo "First build the pinned base repository's StrongCauchy module." >&2
  exit 1
}
cd "$SRC"
while IFS= read -r mod; do
  MOD="$ROOT/modules/$mod"
  lake env bash -c 'export LEAN_PATH="$1:$2/.lake/build/lib/lean:${LEAN_PATH:-}"; lean --root="$1" -DwarningAsError=true -o "$3.olean" "$3.lean"' -- "$ROOT/modules" "$SRC" "$MOD"
done < "$ROOT/modules.txt"
