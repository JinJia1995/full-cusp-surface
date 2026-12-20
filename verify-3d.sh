#!/usr/bin/env bash
# From the repository root, after fetching the pinned dependencies.
set -euo pipefail
cd "$(dirname "$0")"

usage() {
  echo "Usage: bash verify-3d.sh [--full-only | --atlas-only]" >&2
  exit 2
}
(( $# <= 1 )) || usage
case "${1:-}" in
  "")
    echo "Building the base library and checking its theorem index"
    bash verify.sh
    echo "Building three-dimensional local existence"
    bash lean/native3/check.sh .
    ;;
  --full-only)
    echo "Reusing the base and native3 builds"
    ;;
  --atlas-only)
    echo "Checking the first-time result only"
    python3 lean/terminal_atlas/check_statement.py .
    bash lean/terminal_atlas/check.sh .
    echo "Verified Cusp.Branch.Symmetric.strong_order_native3_terminal_atlas"
    exit 0
    ;;
  *) usage ;;
esac

echo "Rebuilding the terminal atlas and checking all four parts of Theorem 1.1"
bash lean/full_cusp/check.sh --jobs "${CUSP_JOBS:-1}" .
echo "Verified Cusp.Branch.Symmetric.theorem_1_1"
