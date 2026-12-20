#!/usr/bin/env bash
# Run after the initial dependency download. For a local Lake checkout
# the same options are forwarded to every invocation of Lake.
set -euo pipefail
cd "$(dirname "$0")"
python3 lean/base/make_audit.py --check
lake "$@" --wfail build
lake "$@" env lean -j 1 -DwarningAsError=true --root=lean/base lean/base/QuickAudit.lean
