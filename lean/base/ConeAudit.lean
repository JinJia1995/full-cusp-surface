import CuspFormation
import Lean.Util.CollectAxioms

/-!
Verify each conclusion in a fresh traversal. The auxiliary existence
and inverse selection results are checked separately from the estimates
that use a given family of physical and graph solutions.
-/
open Lean
run_cmd do
  let env ← getEnv
  let common : Array Name := #[``Cusp.Reg.Cone.cut_growth,
    ``Cusp.Reg.Cone.cut_faces,
    ``Cusp.Reg.Cone.cut_limit,
    ``Cusp.Reg.gate_limit_on,
    ``Cusp.Reg.gate_balance,
    ``Cusp.Reg.coneStep_deriv_nonneg,
    ``Cusp.Reg.cone_low_uniform,
    ``Cusp.Reg.cone_integral_cont,
    ``Cusp.Reg.cone_subcell,
    ``Cusp.Reg.Cone.cut_bound,
    ``Cusp.Reg.System.cone_conditional,
    ``Cusp.Reg.System.cone_comparison,
    ``Cusp.Reg.System.propagate,
    ``Cusp.Reg.mass_zero_of_trace,
    ``Cusp.Reg.trace_of_mass_le_zero,
    ``Cusp.Reg.Exterior.equal,
    ``Cusp.Reg.Related.germ,
    ``Cusp.FromGraph.branch_local,
    ``Cusp.FromGraph.branch_agree,
    ``Cusp.FromGraph.ChartData.overlap,
    ``Cusp.Reg.transfer_bounds,
    ``Cusp.Reg.handoff_bounds,
    ``Cusp.Reg.Prepared.trace,
    ``Cusp.Reg.modify_sub,
    ``Cusp.Reg.matched_patch,
    ``Cusp.Reg.cone_inputs,
    ``Cusp.Reg.System.source_bound,
    ``Cusp.Reg.System.local_bound,
    ``Cusp.Reg.rem_order,
    ``Cusp.Reg.prevent_exit,
    ``Cusp.Reg.cutoff_mass,
    ``Cusp.Reg.slice_words_Icc,
    ``Cusp.Entry.RegularPair.physical_inputs,
    ``Cusp.Entry.RegularPair.physical_energy,
    ``Cusp.Entry.RegularPair.spatial_energy,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.UniformTest.stable_box]
  let checks : Array (Name × Array Name) := #[
    (``Cusp.StripNorm.UniformTest.moving_box, common),
    (``Cusp.StripNorm.UniformTest.moving_contact, common ++ #[``Cusp.StripNorm.UniformTest.moving_box,
    ``Cusp.StripNorm.inverse_columns,
    ``Cusp.StripNorm.inverse_word,
    ``Cusp.StripNorm.restart_radius,
    ``Cusp.StripNorm.restart_bounds,
    ``Cusp.StripNorm.restart_total,
    ``Cusp.StripNorm.restart_of_gap,
    ``Cusp.StripNorm.CauchyStep,
    ``Cusp.StripNorm.PhysicalRun.control,
    ``Cusp.StripNorm.graph_path,
    ``Cusp.StripNorm.SpacingPath.time_contact,
    ``Cusp.Continuation.first_contact,
    ``Cusp.Formation.spacing_at,
    ``Cusp.StripNorm.CauchyStep.paste,
    ``Cusp.Reg.ConeDomain.on_slice]),
    (``Cusp.Reg.prepare, #[``Cusp.Reg.transfer_bounds,
    ``Cusp.Reg.mass_triangle,
    ``Cusp.Reg.modify_sub,
    ``Cusp.Reg.modify_smooth,
    ``Cusp.Reg.System.cone_comparison,
    ``Cusp.Reg.cutoff_mass,
    ``Cusp.Reg.low_uniform]),
    (``Cusp.Reg.Region.uniform_modified, #[``Cusp.Reg.Region.initialRoom_of_outer,
    ``Cusp.Reg.modify_bound,
    ``Cusp.Reg.Region.reference_of_rate,
    ``Cusp.Reg.Region.meet_reference,
    ``Cusp.Reg.slice_words_Icc,
    ``Cusp.Reg.Region.UniformCauchy]),
    (``Cusp.FromGraph.inverse_pair, #[``Cusp.FromGraph.inverse_pair_endpoints,
    ``Cusp.FromGraph.branch_lower,
    ``Cusp.FromGraph.branch_root,
    ``Cusp.FromGraph.branch_strict])]
  for (root, names) in checks do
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
