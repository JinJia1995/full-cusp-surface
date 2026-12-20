#!/usr/bin/env python3
"""Check exact preservation of the public signature before the appended conclusion."""
import pathlib
import sys

here = pathlib.Path(__file__).resolve().parent
baseline = pathlib.Path(sys.argv[1])
if baseline.is_dir():
    baseline = baseline / "lean/native3/modules/FriedrichsNativeStrongOrder.lean"

def sig(path, name):
    return path.read_text().split("theorem Symmetric." + name, 1)[1].split(" := by", 1)[0]

old = sig(baseline, "strong_order_native3")
new = sig(here / "modules/TerminalNative3.lean", "strong_order_native3_terminal_atlas")
projection = sig(here / "modules/TerminalNative3Projection.lean",
                 "native3_atlas_preserves_original_statement")
if projection != old or new != old + " ∧ TerminalCuspAtlas hr period hp U T":
    raise SystemExit("Unexpected statement difference")
print("All hypotheses, quantifiers, and old conclusions match exactly.")
