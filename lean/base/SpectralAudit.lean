import CuspFormation
import Lean.Util.CollectAxioms

/-!
Check the path from a single physical field to the longitudinal cusp.
This includes both continuation arguments, the two energy bounds, the
construction of the four reference trajectories and the physical rate.
-/
open Lean
run_cmd do
  let env ← getEnv
  let checks : Array (Name × Array Name) := #[
    (``Cusp.StripNorm.UniformTest.plane_cusp, #[
    ``Cusp.StripNorm.UniformTest.corridor_cusp,
    ``Cusp.StripNorm.BoundaryControl.bracket,
    ``Cusp.StripNorm.CoreLaw.invert,
    ``Cusp.StripNorm.spectral_persistence,
    ``Cusp.StripNorm.vary_arguments,
    ``Cusp.StripNorm.SymbolLaws.near,
    ``Cusp.StripNorm.SymbolLaws.medium,
    ``Cusp.StripNorm.SymbolLaws.core,
    ``Cusp.StripNorm.level_uk_continuousAt,
    ``Cusp.StripNorm.UniformTest.levelGraph_continuousAt,
    ``Cusp.StripNorm.OnCorridor.levelGraph_eq,
    ``Cusp.Entry.RegularPair.value_of_spatial,
    ``Cusp.Reg.PhysicalMatch.root_pair,
    ``Cusp.Reg.PhysicalMatch.spectral_entry,
    ``Cusp.Reg.PhysicalMatch.equation,
    ``Cusp.StripNorm.NativeRun.slice_equation_of_germs,
    ``Cusp.StripNorm.BoundaryControl.cut,
    ``Cusp.StripNorm.RootEquation.cut,
    ``Cusp.StripNorm.BoundaryControl.scalar,
    ``Cusp.StripNorm.reference_margin,
    ``Cusp.StripNorm.UniformTest.range_on_prefix,
    ``Cusp.StripNorm.UniformTest.spectral_closure,
    ``Cusp.StripNorm.NativeRun.root_equation,
    ``Cusp.StripNorm.PhysicalTests.cut,
    ``Cusp.StripNorm.UniformTest.physical_bounds,
    ``Cusp.StripNorm.UniformTest.physical_cusp,
    ``Cusp.SimpleWave.Reference.track_deriv,
    ``Cusp.SimpleWave.Reference.corridor_time,
    ``Cusp.SimpleWave.Reference.wall_arc,
    ``Cusp.Reg.PatchCover.displacement,
    ``Cusp.Reg.PatchCover.budget,
    ``Cusp.SimpleWave.Reference.track_clearance,
    ``Cusp.SimpleWave.Reference.clearance,
    ``Cusp.Reg.ArcData.wall,
    ``Cusp.StripNorm.PlaneTests.budget,
    ``Cusp.StripNorm.prefixTime_smooth,
    ``Cusp.StripNorm.prefixTime_range,
    ``Cusp.StripNorm.prefixTime_germ,
    ``Cusp.StripNorm.prefixField_germ,
    ``Cusp.StripNorm.prefixField_smooth,
    ``Cusp.StripNorm.field_transfer,
    ``Cusp.SimpleWave.cubic_distance,
    ``Cusp.SimpleWave.cusp_scale,
    ``Cusp.StripNorm.Realizes.eulerian_rate,
    ``Cusp.StripNorm.Realizes.field_labels,
    ``Cusp.StripNorm.AlongLabels.field,
    ``Cusp.StripNorm.UniformTest.corridor_contact,
    ``Cusp.StripNorm.UniformTest.datum_contact,
    ``Cusp.StripNorm.UniformTest.reference_estimates,
    ``Cusp.StripNorm.UniformTest.moving_contact,
    ``Cusp.StripNorm.UniformTest.moving_box,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.SliceData.realize,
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
    ``Cusp.StripNorm.AtPoint.label_product,
    ``Cusp.SimpleWave.contact_radius,
    ``Cusp.SimpleWave.physical_radius,
    ``Cusp.StripNorm.Realizes.pointwise_cusp])]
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
