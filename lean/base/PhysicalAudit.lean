import CuspFormation
import Lean.Util.CollectAxioms

/-!
Check the two conclusions independently. Both must use the change of
variables, the physical equation, localization to the comparison charts
and both energy estimates. The second must also use the contact argument.
-/
open Lean
run_cmd do
  let env ← getEnv
  let common : Array Name := #[``Cusp.Entry.label_det,
    ``Cusp.Entry.label_volume,
    ``Cusp.Entry.slice_graph,
    ``Cusp.Entry.slice_smooth,
    ``Cusp.Entry.slice_rate,
    ``Cusp.Entry.slice_inj,
    ``Cusp.Entry.slice_jacobian,
    ``Cusp.Entry.reciprocal_margin,
    ``Cusp.Entry.RegularPair.physical_energy,
    ``Cusp.Entry.RegularPair.patch_energy,
    ``Cusp.Entry.RegularPair.physical_inputs,
    ``Cusp.Entry.sliceMap,
    ``Cusp.Entry.physicalMass,
    ``Cusp.Entry.RegularPair.Patch,
    ``Cusp.Germ.mixed_eventuallyEq,
    ``Cusp.Entry.RegularPair.spatial_energy,
    ``Cusp.Entry.physical_times,
    ``Cusp.Entry.RegularPair.mixed_physical,
    ``Cusp.StripNorm.ordinary_eq_plain,
    ``Cusp.Cell.cell_embedding,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.restore_sources,
    ``Cusp.StripNorm.Window.restore_state,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.Window.integral_budget,
    ``Cusp.StripNorm.UniformTest.shared_center,
    ``Cusp.StripNorm.close_prefix,
    ``Cusp.StripNorm.UniformTest.stable_box]
  let extra : Array Name := #[``Cusp.StripNorm.UniformTest.box_contact,
    ``Cusp.StripNorm.graph_path,
    ``Cusp.StripNorm.SpacingPath.time_contact,
    ``Cusp.Continuation.first_contact,
    ``Cusp.Formation.spacing_at]
  let box := ``Cusp.StripNorm.UniformTest.physical_box
  let contact := ``Cusp.StripNorm.UniformTest.physical_contact
  for root in #[box, contact] do
    let names := if root == contact then common ++ extra else common
    let (_, result) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in names do
      unless result.visited.contains n do
        throwError "Missing dependency of {root} in its proof: {n}"
      logInfo m!"Checked dependency {n}"
    let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
    for n in result.axioms do
      unless allowed.contains n do
        throwError "Unexpected axiom {n}"
    logInfo m!"Verified {names.size} dependencies of {root} with {result.axioms}"
