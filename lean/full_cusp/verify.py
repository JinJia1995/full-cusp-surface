"""Rebuild the full cusp modules and audit all their safe Lean declarations."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
MATHLIB = "c44e0c8ee63ca166450922a373c7409c5d26b00b"
LIB = Path(".lake/build/lib/lean")
LEAN = ["lean", "-j1", "-DwarningAsError=true"]
# Direct imports outside this add-on. Local scratch modules are never inputs.
EXTERNAL = frozenset("""
BranchInverse
BranchSolve
CartesianMeasure
CartesianSystem
CubicDistance
CuspScale
CylinderData
EntryLipschitz
FiberMinimum
FriedrichsNativeRegularStep
FriedrichsSmoothJetCommute
Germ
LevelInverse
Mathlib.Algebra.Order.ToIntervalMod
Mathlib.Analysis.BoundedVariation
Mathlib.Analysis.Calculus.ContDiff.RCLike
Mathlib.Analysis.Calculus.Deriv.MeanValue
Mathlib.Analysis.Calculus.FDeriv.Extend
Mathlib.Analysis.Calculus.ParametricIntegral
Mathlib.Analysis.Convex.Caratheodory
Mathlib.Analysis.InnerProductSpace.PiL2
Mathlib.Analysis.InnerProductSpace.ProdL2
Mathlib.Analysis.Normed.Module.FiniteDimension
Mathlib.Analysis.NormedSpace.HahnBanach.Separation
Mathlib.Analysis.ODE.PicardLindelof
Mathlib.Analysis.SpecialFunctions.SmoothTransition
Mathlib.Analysis.SpecialFunctions.Sqrt
Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
Mathlib.Tactic.Linarith
Mathlib.Tactic.Positivity
Mathlib.Topology.LocallyConstant.Basic
Mathlib.Topology.MetricSpace.Thickening
RightClassical
SlabJets
SlabUniform
SliceNorm
SobolevMollifier
TerminalActualSubsequence
TerminalAtlas
TerminalExteriorHandoff
TerminalFiberJets
TerminalGraphActualLimit
TerminalNative3
TerminalPosition
ZerothUniqueness
""".split())
REQUIRED = (
    "Cusp.Branch.Symmetric.theorem_1_1",
    "Cusp.FullClock.FrameData.paper_tube",
    "Cusp.FullClock.Setup.paper_branch",
    "Cusp.FullClock.Setup.paper_label",
    "Cusp.FullAtlas.Cuts.Geometry.spacing_time",
    "Cusp.FullClock.Foliation.paper_holder",
    "Cusp.Branch.Symmetric.paper_approximation",
    "Cusp.Cartesian.physical_development",
    "Cusp.FullClock.PaperApprox.congr",
    "Cusp.FullClock.PaperApprox.strong",
    "Cusp.Branch.Symmetric.strong_order_native3_complete_cusp",
    "Cusp.Branch.Symmetric.complete_cusp_with_amplitude",
    "Cusp.Branch.Symmetric.physical_cusp_surface",
    "Cusp.FullClock.WeakMaximalBoundary.membership",
    "Cusp.FullClock.MaximalBoundary.representative",
    "Cusp.FullAtlas.Cuts.Geometry.joint",
    "Cusp.FullBoundary.compatible_intrinsic",
    "Cusp.FullClock.Complete.maximal",
    "Cusp.FullBoundary.Development.reaches_initial",
    "Cusp.FullClock.Formation.first_slice",
    "Cusp.FullAtlas.Cuts.Geometry.incoming",
    "Cusp.FullClock.Foliation.mass_expansion",
    "Cusp.FullClock.FrameData.simple_uniform",
    "Cusp.FullClock.FrameData.gradient_uniform",
    "Cusp.FullClock.complete_with_amplitude",
    "Cusp.FullClock.FrameData.restart",
    "Cusp.FullClock.FrameData.constants",
    "Cusp.Branch.Symmetric.strong_order_native3_full_cusp",
    "Cusp.FullClock.greatest_incoming",
    "Cusp.FullClock.glued_solution",
    "Cusp.FullClock.coverage",
    "Cusp.FullBoundary.fixed_incoming",
    "Cusp.FullAtlas.Chart.full_cusp_atlas",
    "Cusp.FullClock.FrameData.bridge",
    "Cusp.FullClock.FrameData.Jphys_bound",
    "Cusp.FullClock.FrameData.Pphys_bound",
)


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def manifest(folder, prefix):
    names = (folder / "modules.txt").read_text(encoding="utf-8").splitlines()
    require(names and len(names) == len(set(names)), f"Empty or duplicate entries in {folder}/modules.txt")
    for name in names:
        require(re.fullmatch(prefix + r"[A-Za-z0-9_]+", name), f"Invalid module name {name!r}")
    mod = folder / "modules"
    if prefix == "FullCusp":
        require(not mod.is_symlink() and all(p.is_file() and not p.is_symlink() for p in mod.iterdir()),
                "Expected a flat directory of regular full cusp source files")
        actual = {p.name for p in mod.iterdir() if p.name != ".DS_Store"}
    else:
        actual = {p.relative_to(mod).as_posix() for p in mod.rglob("*.lean")}
    diff = actual ^ {n + ".lean" for n in names}
    require(not diff, f"{folder}/modules.txt does not match the sources {sorted(diff)}")
    return names


def without_comments(text, name):
    # Preserve line breaks and do not let a nested comment hide the next command.
    depth = 0
    code = []
    for line in text.splitlines():
        start = 0
        while start < len(line):
            if line.startswith("/-", start):
                depth += 1
                code.append(" ")
                start += 2
            elif depth and line.startswith("-/", start):
                depth -= 1
                start += 2
            elif not depth and line.startswith("--", start):
                break
            else:
                if not depth:
                    code.append(line[start])
                start += 1
        code.append("\n")
    require(depth == 0, f"Unclosed comment in {name}")
    return "".join(code)


def sources(folder, names, trusted, overlay):
    imports = {}
    for name in names:
        path = folder / "modules" / (name + ".lean")
        code = without_comments(path.read_text(encoding="utf-8"), name)
        # The source screen is a diagnostic. Lean checks the proof dependencies below.
        if overlay:
            bad = re.search(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|"
                            r"implemented_by|extern|elab|syntax|macro|initialize|builtin_initialize|"
                            r"run_cmd|run_tac|prelude)\b|#(?!print axioms )", code)
            require(not bad, f"Unsupported command in {name} near {bad and bad.group()!r}")
        deps = []
        for line in code.splitlines():
            if not re.search(r"\bimport\b", line):
                continue
            match = re.fullmatch(r"\s*import\s+([A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*)\s*", line)
            require(match, f"Expected one import per line in {name} near {line!r}")
            dep = match[1]
            require(dep in trusted or dep in imports or dep.startswith("Mathlib."),
                    f"{name} imports unknown or later module {dep}")
            if overlay:
                require(dep in imports or dep in EXTERNAL, f"Unapproved external import {dep} in {name}")
            deps.append(dep)
        require(deps, f"No imports in {name}")
        imports[name] = deps
    return imports


def audit_source(graph):
    # Inspect module-local constants, including private declarations and generated
    # lemmas. A single traversal shares the visited set across all theorems.
    imports = "\n".join("import " + n for n in graph)
    modules = ",\n    ".join(
        "(`" + name + ", #[`Init, " + ", ".join("`" + dep for dep in deps) + "])"
        for name, deps in graph.items())
    required = ",\n    ".join("``" + n for n in REQUIRED)
    return imports + """
import Lean.Util.CollectAxioms

-- This application fixes every hypothesis of the manuscript entry point.
-- In particular it rules out an extra Cauchy theory or a given graph.
example {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
    {B : E → Cusp.LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
    (sys : Cusp.Branch.Symmetric A D B Ω)
    (prof : Cusp.Branch.Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    Cusp.FullClock.Theorem11 A D B Ω f w x₀ ℓ :=
  Cusp.Branch.Symmetric.theorem_1_1 sys prof ℓ unit

open Lean
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 50000 in
run_cmd do
  let env ← getEnv
  let modules : Array (Name × Array Name) := #[
    """ + modules + """]
  let required : Array Name := #[
    """ + required + """]
  let mut roots : Array Name := #[]
  for (m, deps) in modules do
    let some i := env.getModuleIdx? m | throwError "Missing module {m}"
    let data := env.header.moduleData[i]!
    unless data.imports.map (·.module) == deps do
      throwError "Unexpected imports of {m}"
    for c in data.constants do
      -- Lean emits unsafe compiler specializations. They are not proof roots.
      -- The dependency traversal below still follows every edge from a safe root.
      if c.isUnsafe then continue
      if let .axiomInfo _ := c then
        throwError "Axiom declaration {c.name} in {m}"
      unless (env.checked.get.find? c.name).isSome do
        throwError "Missing kernel declaration {c.name} in {m}"
      roots := roots.push c.name
  for n in required do
    let some c := env.find? n | throwError "Missing declaration {n}"
    unless roots.contains n && c.isTheorem do
      throwError "Expected an add-on theorem named {n}"
  let (_, result) := ((roots.forM Lean.CollectAxioms.collect).run env).run {}
  -- CollectAxioms silently ignores a missing name. Check its entire
  -- dependency traversal against the kernel environment as well.
  for n in result.visited do
    unless (env.checked.get.find? n).isSome do
      throwError "Missing kernel dependency {n}"
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in result.axioms do
    unless allowed.contains n do
      throwError "Unexpected transitive axiom {n}"
  logInfo m!"Checked {roots.size} safe declarations from {modules.size} modules. Axioms {result.axioms}"
"""


def rebuild(graph, folder, build, base, env, jobs):
    def compile_module(name):
        src = folder / "modules"
        cmd = LEAN + [f"--root={src}", "-o", build / (name + ".olean"), src / (name + ".lean")]
        subprocess.run(cmd, cwd=base, env=env, check=True)

    pending = {name: set(deps).intersection(graph) for name, deps in graph.items()}
    running, done = {}, set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            for name in list(pending):
                if len(running) >= jobs:
                    break
                if pending[name] <= done:
                    del pending[name]
                    print(f"Building {name}", flush=True)
                    running[pool.submit(compile_module, name)] = name
            require(running, "Cycle in the import graph")
            for future in wait(running, return_when=FIRST_COMPLETED).done:
                future.result()
                done.add(running.pop(future))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--sources-only", action="store_true", help="validate manifests and imports without Lean")
    p.add_argument("--offline", action="store_true", help="skip Lake and use cached package objects")
    p.add_argument("--jobs", type=int, default=1, help="maximum simultaneous single-threaded Lean processes")
    p.add_argument("checkout", type=Path, nargs="?", default=HERE.parents[1],
                   help="project root with lakefile.toml, defaults to the root of this repository")
    p.add_argument("base_oleans", type=Path, nargs="?", help="trusted output of verify.sh")
    p.add_argument("native3_oleans", type=Path, nargs="?", help="trusted output of lean/native3/check.sh")
    p.add_argument("atlas_oleans", type=Path, nargs="?", help="reuse a trusted atlas build instead of rebuilding")
    args = p.parse_args()
    require(args.jobs > 0, "--jobs must be positive")
    base = args.checkout.resolve()
    atlas = base / "lean/terminal_atlas"
    lock = json.loads((base / "lake-manifest.json").read_text(encoding="utf-8"))
    versions = {pkg["name"]: pkg.get("rev") for pkg in lock["packages"]}
    require(versions.get("mathlib") == MATHLIB, "Unexpected Mathlib revision")
    require((base / "lean-toolchain").read_text().strip() == "leanprover/lean4:v4.19.0",
            "Expected the Lean 4.19.0 checkout")
    config = (base / "lakefile.toml").read_text(encoding="utf-8")
    libraries = set(re.findall(r'\[\[lean_lib\]\]\s+name = "(\w+)"', config))
    trusted = libraries.union(manifest(base / "lean/native3", "Friedrichs"))
    atlas_graph = sources(atlas, manifest(atlas, "Terminal"),
                          trusted | {"Lean.Util.FoldConsts", "Lean.Elab.Command"}, False)
    graph = sources(HERE, manifest(HERE, "FullCusp"), trusted.union(atlas_graph), True)
    subprocess.run([sys.executable, "-B", atlas / "check_statement.py", base], check=True)
    print(f"Validated the import order of {len(graph)} full cusp modules.", flush=True)
    if args.sources_only:
        print("Source checks only. No Lean proofs checked.")
        return

    base_lib = (args.base_oleans or base / LIB).resolve()
    native_lib = (args.native3_oleans or base / "lean/native3/modules").resolve()
    require((base_lib / "StrongCauchy.olean").is_file(), "Run bash verify.sh in the checkout first.")
    require((native_lib / "FriedrichsNativeStrongOrder.olean").is_file(),
            "Run bash lean/native3/check.sh . in the checkout first.")
    env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    env.pop("LEAN_PATH", None)
    version = subprocess.check_output(["lean", "--version"], cwd=base, env=env, text=True)
    require("version 4.19.0," in version, f"Unexpected Lean version {version.strip()}")
    packages = base / lock["packagesDir"]
    mathlib = packages / "mathlib" / LIB
    if args.atlas_oleans:
        cached = args.atlas_oleans.resolve()
        for name in atlas_graph:
            require((cached / (name + ".olean")).is_file(), f"Missing cached atlas module {name}")
    to_build = graph if args.atlas_oleans else {**atlas_graph, **graph}
    missing = sorted({dep for deps in to_build.values() for dep in deps if dep.startswith("Mathlib.")
                      and not mathlib.joinpath(*dep.split(".")).with_suffix(".olean").is_file()})
    if missing:
        require(not args.offline, "Missing cached imports. Run lake build " + " ".join(missing))
        subprocess.run(["lake", "build"] + missing, cwd=base, env=env, check=True)

    with tempfile.TemporaryDirectory(prefix="full_cusp_") as scratch:
        build = Path(scratch).resolve()
        paths = [build] + ([cached] if args.atlas_oleans else []) + [native_lib, base_lib]
        paths.extend(packages / name / LIB for name in reversed(versions) if name != "mathlib")
        paths.append(mathlib)
        env["LEAN_PATH"] = os.pathsep.join(map(str, paths))
        if not args.atlas_oleans:
            rebuild(atlas_graph, atlas, build, base, env, args.jobs)
        rebuild(graph, HERE, build, base, env, args.jobs)
        subprocess.run(LEAN + ["--stdin"], cwd=base, env=env, check=True,
                       input=audit_source(graph), text=True)


if __name__ == "__main__":
    try:
        main()
    except (OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))
