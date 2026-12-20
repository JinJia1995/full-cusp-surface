import CuspFormation
import Lean.Util.CollectAxioms

/-!
The main theorem uses the comparison theorem, the scalar inverse and
the physical blowup argument. The estimates on a regular patch and
the smooth exterior branch have separate roots in this audit.
-/
open Lean
run_cmd do
  let env ← getEnv
  let common : Array Name := #[``Cusp.SimpleWave.Axes.box,
    ``Cusp.SimpleWave.Axes.constant_period,
    ``Cusp.SimpleWave.Axes.spatial,
    ``Cusp.SimpleWave.Axes.frame,
    ``Cusp.SimpleWave.Axes.center,
    ``Cusp.SimpleWave.Axes.reach,
    ``Cusp.SimpleWave.Axes.at_point,
    ``Cusp.SimpleWave.taper_spec,
    ``Cusp.SimpleWave.taper_rate_off_bands,
    ``Cusp.SimpleWave.mem_bands_iff,
    ``Cusp.SimpleWave.plane_reference,
    ``Cusp.SimpleWave.plane_rate,
    ``Cusp.SimpleWave.plane_phi_y,
    ``Cusp.SimpleWave.planeState_smooth,
    ``Cusp.StripNorm.UniformTest.moving_contact,
    ``Cusp.StripNorm.UniformTest.moving_box,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.restart_of_gap,
    ``Cusp.StripNorm.PhysicalRun.control,
    ``Cusp.StripNorm.CauchyStep.paste,
    ``Cusp.StripNorm.SpacingPath.time_contact,
    ``Cusp.Reg.System.cone_comparison,
    ``Cusp.Reg.System.propagate,
    ``Cusp.Reg.matched_patch,
    ``Cusp.Entry.RegularPair.spatial_energy]
  let checks : Array (Name × Array Name) := #[
    (``Cusp.StripNorm.UniformTest.reference_contact, common),
    (``Cusp.StripNorm.UniformTest.datum_contact, common ++ #[``Cusp.StripNorm.UniformTest.reference_contact,
    ``Cusp.StripNorm.realize_family,
    ``Cusp.StripNorm.Realizes.agree,
    ``Cusp.StripNorm.SliceData.realize,
    ``Cusp.StripNorm.Realizes.blowup,
    ``Cusp.StripNorm.contact_diverges,
    ``Cusp.StripNorm.contact_approach,
    ``Cusp.SimpleWave.Datum.window,
    ``Cusp.SimpleWave.invert_label,
    ``Cusp.SimpleWave.Datum.in_level,
    ``Cusp.SimpleWave.Datum.label_pos,
    ``Cusp.SimpleWave.Datum.speed_factor,
    ``Cusp.SimpleWave.Datum.tangent,
    ``Cusp.SimpleWave.Datum.compression_band,
    ``Cusp.SimpleWave.terminal_of_compression,
    ``Cusp.SimpleWave.terminal_minimum,
    ``Cusp.SimpleWave.quadratic_minimum,
    ``Cusp.SimpleWave.small_rectangle,
    ``Cusp.FromGraph.Bracket.select,
    ``Cusp.FromGraph.Bracket.root,
    ``Cusp.FromGraph.level_inverse,
    ``Cusp.FromGraph.level_section,
    ``Cusp.FromGraph.level_linear,
    ``Cusp.FromGraph.periodic_extension,
    ``Cusp.FromGraph.levelGraph_extend,
    ``Cusp.FromGraph.level_jet_periodic,
    ``Cusp.FromGraph.LevelLaw.chart,
    ``Cusp.FromGraph.LevelLaw.chartAt,
    ``Cusp.FromGraph.level_rates,
    ``Cusp.FromGraph.levelGraph_smooth]),
    (``Cusp.Reg.MovingRegion.level_patch, #[``Cusp.Reg.MovingRegion.level_transfer,
    ``Cusp.Reg.MovingRegion.level_stability_periodic,
    ``Cusp.Reg.MovingRegion.level_closeness,
    ``Cusp.Reg.level_periodic_word,
    ``Cusp.Reg.System.cone_comparison,
    ``Cusp.Reg.cone_low_uniform,
    ``Cusp.FromGraph.inverse_pair,
    ``Cusp.FromGraph.bracket_open_of_slice,
    ``Cusp.FromGraph.bracket_open,
    ``Cusp.FromGraph.branch_slope_period,
    ``Cusp.FromGraph.Bracket.select,
    ``Cusp.FromGraph.level_inverse,
    ``Cusp.FromGraph.periodic_extension]),
    (``Cusp.SimpleWave.Datum.outer_extension, #[``Cusp.SimpleWave.outer_interval,
    ``Cusp.SimpleWave.exterior_minimum,
    ``Cusp.SimpleWave.slope_interval,
    ``Cusp.SimpleWave.terminal_gap,
    ``Cusp.SimpleWave.outer_value,
    ``Cusp.SimpleWave.outer_solution,
    ``Cusp.SimpleWave.outer_local,
    ``Cusp.SimpleWave.outer_rate,
    ``Cusp.SimpleWave.OuterSlice.restrict,
    ``Cusp.SimpleWave.OuterSlice.inverse_spec,
    ``Cusp.SimpleWave.OuterSlice.monotone,
    ``Cusp.SimpleWave.OuterSlice.expand,
    ``Cusp.FromGraph.level_section])]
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
