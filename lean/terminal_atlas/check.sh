#!/usr/bin/env bash
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
base="$(cd "${1:?usage: check.sh PINNED_CHECKOUT [BASE_OLEANS] [NATIVE3_OLEANS]}" && pwd)"
base_lib="$(cd "${2:-$base/.lake/build/lib/lean}" && pwd)"
native_lib="$(cd "${3:-$base/lean/native3/modules}" && pwd)"
test -f "$base_lib/StrongCauchy.olean" || { echo "Build the pinned StrongCauchy dependency first." >&2; exit 1; }
test -f "$native_lib/FriedrichsNativeStrongOrder.olean" || { echo "Build the pinned native3 overlay first." >&2; exit 1; }
build="$(mktemp -d)"
trap 'rm -rf "$build"' EXIT
python3 - "$here/modules" <<'PYTHON'
import pathlib, re, sys
for p in pathlib.Path(sys.argv[1]).glob("*.lean"):
    text = re.sub(r"/-.*?-/", "", p.read_text(), flags=re.S)
    text = re.sub(r"--[^\n]*", "", text)
    text = text.replace("`sorryAx", "auditedPlaceholderName") if p.stem == "TerminalAtlasAudit" else text
    if re.search(r"\b(sorry|admit|sorryAx)\b|^\s*axiom\b", text, re.M):
        sys.exit(f"Unexpected proof placeholder or axiom declaration: {p.name}")
PYTHON
cd "$base"
lake env bash -c '
  set -euo pipefail
  export LEAN_PATH="$1:$2:$3:${LEAN_PATH:-}"
  while IFS= read -r module; do
    lean --root="$4/modules" -DwarningAsError=true -o "$1/$module.olean" "$4/modules/$module.lean"
  done < "$4/modules.txt"
' -- "$build" "$native_lib" "$base_lib" "$here"
