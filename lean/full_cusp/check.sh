#!/usr/bin/env bash
# Run from the checkout after bash verify.sh and bash lean/native3/check.sh .
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
exec python3 -B "$here/verify.py" "$@"
