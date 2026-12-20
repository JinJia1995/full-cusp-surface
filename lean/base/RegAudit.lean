import CuspFormation
import Lean.Util.CollectAxioms

/-!
Trace the two conclusions independently. Each proof must use
the estimate for the commutator difference, the regular comparison
on a closed cell, the cutoff at one time, the change of variables
and both strip estimates. The contact statement must also depend
on the continuation argument.
-/
open Lean
run_cmd do
  let env ← getEnv
  let common : Array Name := #[``Cusp.Reg.rem_add_at,
    ``Cusp.Reg.rem_cons,
    ``Cusp.Reg.rem_nil,
    ``Cusp.Reg.rem_order,
    ``Cusp.Reg.rem_control,
    ``Cusp.Reg.commute_dir,
    ``Cusp.Reg.mixed_add_local,
    ``Cusp.Reg.mixed_zero,
    ``Cusp.Reg.mixed_sum_local,
    ``Cusp.Reg.commuted,
    ``Cusp.Reg.defect_split,
    ``Cusp.Reg.System.At.equation,
    ``Cusp.Reg.System.word_bound,
    ``Cusp.Reg.System.spatial_jet,
    ``Cusp.Reg.System.defect_bound,
    ``Cusp.Reg.System.source_bound,
    ``Cusp.Reg.column_derivative,
    ``Cusp.Reg.column_test,
    ``Cusp.Reg.coeff_compact,
    ``Cusp.Reg.coeff_chain,
    ``Cusp.Reg.coeff_uniform,
    ``Cusp.Reg.pair_smooth,
    ``Cusp.Reg.total_smooth,
    ``Cusp.Reg.total_dir,
    ``Cusp.Reg.System.At.compare,
    ``Cusp.Reg.System.local_bound,
    ``Cusp.Reg.flux_zero,
    ``Cusp.Reg.regular_mass_growth,
    ``Cusp.Reg.energy_integral,
    ``Cusp.Reg.Faces.trace,
    ``Cusp.Reg.spatial_cont,
    ``Cusp.Reg.mass_subset,
    ``Cusp.Reg.low_uniform,
    ``Cusp.Reg.prevent_exit,
    ``Cusp.Reg.CellData.chart,
    ``Cusp.Reg.CellData.mass_cont,
    ``Cusp.Reg.System.conditional,
    ``Cusp.Reg.System.Regular.at_of_close,
    ``Cusp.Reg.System.comparison,
    ``Cusp.Reg.shrink_small,
    ``Cusp.Reg.reach_patch,
    ``Cusp.Reg.initial_inputs,
    ``Cusp.Reg.slice_words_on,
    ``Cusp.Reg.slice_words_Icc,
    ``Cusp.Reg.cutoff_bound,
    ``Cusp.Reg.cutoff_mass,
    ``Cusp.Reg.initial_masses,
    ``Cusp.Reg.Covers.patch,
    ``Cusp.Reg.single_inputs,
    ``Cusp.Reg.remTerm,
    ``Cusp.Reg.Solves,
    ``Cusp.Reg.System,
    ``Cusp.Reg.System.At,
    ``Cusp.Reg.System.Sample,
    ``Cusp.Reg.defect,
    ``Cusp.Reg.System.radius,
    ``Cusp.Reg.Faces,
    ``Cusp.Reg.pair,
    ``Cusp.Reg.total,
    ``Cusp.Reg.liftCell,
    ``Cusp.Reg.mass,
    ``Cusp.Reg.CellData,
    ``Cusp.Reg.System.Regular,
    ``Cusp.Reg.Region,
    ``Cusp.Reg.InitialPatch,
    ``Cusp.Reg.Join,
    ``Cusp.Reg.Branches,
    ``Cusp.Reg.Covers,
    ``Cusp.Entry.RegularPair.Safe,
    ``Cusp.Entry.RegularPair.restrict,
    ``Cusp.Entry.label_det,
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
  let box := ``Cusp.StripNorm.UniformTest.single_box
  let contact := ``Cusp.StripNorm.UniformTest.single_contact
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
