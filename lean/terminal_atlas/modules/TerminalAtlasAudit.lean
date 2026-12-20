import TerminalNative3
import Lean.Util.FoldConsts
import Lean.Elab.Command

open Lean Elab Command

namespace TerminalAtlasAudit

private partial def walk (env : Environment) (todo : List Name) (seen : NameSet)
    (axioms : NameSet) : NameSet × NameSet :=
  match todo with
  | [] => (seen, axioms)
  | current :: rest =>
    if seen.contains current then walk env rest seen axioms
    else
      match env.find? current with
      | none => walk env rest (seen.insert current) (axioms.insert current)
      | some info =>
        let next := info.getUsedConstantsAsSet.toList
        let axioms := match info with
          | .axiomInfo _ => axioms.insert current
          | _ => axioms
        walk env (next ++ rest) (seen.insert current) axioms

elab "#check_terminal_atlas_dependencies" : command => do
  let env ← getEnv
  for decl in [`Cusp.Branch.Symmetric.strong_order_native3_terminal_atlas,
      `Cusp.Cartesian.terminal_cusp_atlas_from_approximation,
      `Cusp.Cartesian.all_first_points_from_approximation,
      `Cusp.StripNorm.closed_chart_left_profiles] do
    let (seen, axioms) := walk env [decl] {} {}
    let allowed := [`propext, `Classical.choice, `Quot.sound]
    unless axioms.toList.all (fun n => allowed.contains n) && !seen.contains `sorryAx do
      throwError "Unexpected dependency at {decl}: {axioms.toList}"
    logInfo m!"{decl}: {seen.toList.length} transitive declarations; axioms {axioms.toList}"

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
#check_terminal_atlas_dependencies

end TerminalAtlasAudit
