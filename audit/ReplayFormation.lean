import Lean.Replay
import Lean.Util.Path

/-!
# Kernel replay of the MHD application

Run `lake env lean --run audit/ReplayFormation.lean -- --with-cusp` after
building the root. By default the initial environment contains
only imported dependencies. With --with-cusp the checker also withholds
the upstream cusp modules and replays those together with the MHD
application, using the combined import order. If two modules independently
generated the same theorem, the second proof is checked under a fresh
name and discarded.

Unsafe compiler declarations are counted and never added. The kernel
must accept every application theorem in their absence. A safe local
axiom is an error. We count partial definitions separately because the
Lean compiler also emits partial recursion helpers for total functions.
-/

open Lean

private def isApplication (m : Name) : Bool :=
  (Name.mkSimple "MHDFourCusp").isPrefixOf m

private def cuspNames : IO NameSet := do
  let dir : System.FilePath := ".lake/packages/cuspformation/lean"
  let mut names : NameSet := {}
  for path in ["base", "native3/modules", "terminal_atlas/modules", "full_cusp/modules"] do
    for entry in ← (dir / path).readDir do
      if entry.fileName.endsWith ".lean" then
        names := names.insert (Name.mkSimple (entry.fileName.dropRight 5))
  return names

private def partitionModules (all : ImportState) (upstream : NameSet) :
    ImportState × Array (Name × ModuleData) := Id.run do
  let mut base : ImportState := {}
  let mut app := #[]
  for m in all.moduleNames, dat in all.moduleData, r in all.regions do
    if isApplication m || upstream.contains m then
      app := app.push (m, dat)
    else
      base := { moduleNameSet := base.moduleNameSet.insert m
                moduleNames := base.moduleNames.push m
                moduleData := base.moduleData.push dat
                regions := base.regions.push r }
  return (base, app)

private def dependencyEnvironment (s : ImportState) (upstream : NameSet) : IO Environment := do
  let imports := s.moduleNames.map fun m => ({ module := m } : Import)
  for dat in s.moduleData do
    for i in dat.imports do
      if !i.runtimeOnly && (isApplication i.module || upstream.contains i.module) then
        throw <| IO.userError s!"Dependency imports withheld module {i.module}"
  finalizeImport s imports {} 0 false false

private def checkDuplicate (env : Environment) (previous current : ConstantInfo) : IO Unit := do
  let .thmInfo a := previous | throw <| IO.userError s!"Duplicate {previous.name}"
  let .thmInfo b := current | throw <| IO.userError s!"Duplicate {current.name}"
  unless a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
      a.all == b.all do
    throw <| IO.userError s!"Inconsistent duplicate theorem {a.name}"
  let n := Name.str b.name "_replayCopy"
  let copy := ConstantInfo.thmInfo { b with name := n, all := [n] }
  let _ ← env.replay (({} : Std.HashMap Name ConstantInfo).insert n copy)

private def replayApplication (base : Environment) (app : Array (Name × ModuleData)) :
    IO Unit := do
  if app.isEmpty then
    throw <| IO.userError "No application modules found"
  let mut env := base
  let mut checked := 0
  let mut proofs := 0
  let mut repeats := 0
  let mut runtime := 0
  let mut runtimeStubs := 0
  let mut partials := 0
  let mut otherPartial := 0
  let mut applicationEntries := 0
  let mut applicationProofs := 0
  let mut applicationRepeats := 0
  for i in [:app.size] do
    let (m, dat) := app[i]!
    let mut fresh : Std.HashMap Name ConstantInfo := {}
    let mut repeated := #[]
    let oldProofs := proofs
    for ci in dat.constants do
      if ci.isUnsafe then
        match ci with
        | .defnInfo _ => runtime := runtime + 1
        | .axiomInfo _ => runtimeStubs := runtimeStubs + 1
        | _ => throw <| IO.userError s!"Unexpected unsafe declaration {ci.name}"
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Unexpected logical axiom {ci.name} in {m}"
      if ci.isPartial then
        partials := partials + 1
        unless (toString ci.name).endsWith "._unsafe_rec" do
          otherPartial := otherPartial + 1
          IO.println s!"Omitting partial definition {ci.name}"
        continue
      if let .thmInfo _ := ci then
        proofs := proofs + 1
      if let some prev := env.toKernelEnv.find? ci.name then
        repeated := repeated.push (prev,ci)
      else
        if fresh.contains ci.name then
          throw <| IO.userError s!"Repeated name {ci.name} in {m}"
        fresh := fresh.insert ci.name ci
    try
      -- Separate Lean's per-file private-name index, preserving the entire
      -- kernel environment of declarations checked in previous modules.
      env ← (Environment.ofKernelEnv env.toKernelEnv).replay fresh
      for (a,b) in repeated do
        checkDuplicate env a b
      for ci in dat.constants do
        if ci.isUnsafe || ci.isPartial then continue
        unless (env.toKernelEnv.find? ci.name).isSome do
          throw <| IO.userError s!"Declaration missing after replay {ci.name}"
    catch e =>
      throw <| IO.userError s!"Replay failed at module {i+1} ({m})\n{e}"
    if isApplication m then
      applicationEntries := applicationEntries + fresh.size + repeated.size
      applicationProofs := applicationProofs + (proofs - oldProofs)
      applicationRepeats := applicationRepeats + repeated.size
    repeats := repeats + repeated.size
    checked := checked + fresh.size + repeated.size
    if (i+1) % 25 == 0 || i+1 == app.size then
      IO.println s!"[{i+1}/{app.size}] {m}, {proofs} theorem entries so far"
      (← IO.getStdout).flush
  IO.println s!"Replayed {checked} declaration entries in {app.size} modules. Checked {proofs} theorem entries including {repeats} repeated names."
  IO.println s!"MHD has {applicationEntries} entries, {applicationProofs} theorems, {applicationRepeats} repeats."
  if checked > applicationEntries then
    IO.println s!"Cusp has {checked - applicationEntries} entries, {proofs - applicationProofs} theorems, {repeats - applicationRepeats} repeats."
  IO.println s!"Excluded {runtime} unsafe definitions, {runtimeStubs} unsafe stubs, {partials - otherPartial} recursion helpers and {otherPartial} other partial definitions."

def main (args : List String) : IO Unit := do
  let upstream ← match args with
    | [] => pure ({} : NameSet)
    | ["--with-cusp"] => cuspNames
    | _ => throw (IO.userError "Usage: lean --run audit/ReplayFormation.lean [-- --with-cusp]")
  initSearchPath (← findSysroot)
  let (base, app) ← withImporting do
    let (_, all) ← (importModulesCore #[{ module := `MHDFourCusp }]).run
    let (s, app) := partitionModules all upstream
    return (← dependencyEnvironment s upstream, app)
  let n := (app.filter fun (m,_) => isApplication m).size
  if n == 0 || (!upstream.isEmpty && n == app.size) then
    throw <| IO.userError "Missing modules in the requested replay"
  IO.println s!"Loaded {base.header.moduleNames.size} external modules. Replaying {n} MHD and {app.size - n} upstream cusp modules."
  (← IO.getStdout).flush
  replayApplication base app
