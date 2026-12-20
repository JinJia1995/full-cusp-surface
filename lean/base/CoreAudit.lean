import CuspFormation
import Lean.Util.CollectAxioms

/-!
Check that the proof of the longitudinal cusp theorem uses the physical
comparison, both levels of the energy argument, the first failure
argument and the two scalar estimates at the terminal slice.
-/
open Lean
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Cusp.StripNorm.UniformTest.corridor_cusp, #[
    ``Cusp.StripNorm.UniformTest.corridor_contact,
    ``Cusp.StripNorm.UniformTest.datum_contact,
    ``Cusp.StripNorm.UniformTest.reference_estimates,
    ``Cusp.StripNorm.UniformTest.moving_contact,
    ``Cusp.StripNorm.UniformTest.moving_box,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.SliceData.realize,
    ``Cusp.StripNorm.CoreLaw.invert,
    ``Cusp.StripNorm.CoreLaw.gain,
    ``Cusp.StripNorm.CoreLaw.persist,
    ``Cusp.StripNorm.BoundaryControl.identify,
    ``Cusp.StripNorm.OnCorridor.root,
    ``Cusp.FromGraph.slope_persistence,
    ``Cusp.SimpleWave.Axes.relabel,
    ``Cusp.SimpleWave.Axes.representative_exists,
    ``Cusp.FromGraph.bracket_open,
    ``Cusp.Reg.wall_budget,
    ``Cusp.Reg.MovingRegion.wall_transfer,
    ``Cusp.Reg.PhysicalMatch.matched,
    ``Cusp.Reg.System.cone_comparison,
    ``Cusp.Reg.matched_patch,
    ``Cusp.Entry.RegularPair.spatial_energy,
    ``Cusp.StripNorm.PhysicalTests.boundary,
    ``Cusp.StripNorm.PhysicalTests.matched,
    ``Cusp.StripNorm.corridor_same,
    ``Cusp.StripNorm.NativeRun.fromCorridor,
    ``Cusp.StripNorm.NativeRun.toRun,
    ``Cusp.StripNorm.PhysicalRun.control,
    ``Cusp.StripNorm.CauchyStep.paste,
    ``Cusp.StripNorm.SpacingPath.time_contact,
    ``Cusp.StripNorm.Realizes.blowup,
    ``Cusp.StripNorm.Realizes.position_limit,
    ``Cusp.StripNorm.GraphInterval.position_modulus,
    ``Cusp.StripNorm.GraphInterval.position_low,
    ``Cusp.SimpleWave.Reference.fiber_window,
    ``Cusp.SimpleWave.Reference.shape_window,
    ``Cusp.SimpleWave.Reference.locate,
    ``Cusp.SimpleWave.fiber_minimum,
    ``Cusp.SimpleWave.fiber_taylor,
    ``Cusp.SimpleWave.fiber_cubic,
    ``Cusp.SimpleWave.Axes.point_withLabel,
    ``Cusp.StripNorm.GraphInterval.fiber_position_deriv,
    ``Cusp.StripNorm.GraphInterval.fiberJet_deriv,
    ``Cusp.StripNorm.GraphInterval.fiberJet_le,
    ``Cusp.StripNorm.GraphInterval.line_tilt,
    ``Cusp.StripNorm.GraphInterval.line_value,
    ``Cusp.StripNorm.Realizes.longitudinal,
    ``Cusp.StripNorm.Realizes.along_labels,
    ``Cusp.StripNorm.Realizes.all_rates,
    ``Cusp.StripNorm.GraphInterval.compression,
    ``Cusp.StripNorm.Realizes.label_gradient,
    ``Cusp.StripNorm.AtPoint.label_product])]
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
