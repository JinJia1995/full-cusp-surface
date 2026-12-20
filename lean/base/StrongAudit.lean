import CuspFormation
import Lean.Util.CollectAxioms

/-!
Check that the physical theorem actually uses the estimates for both
ends of the hierarchy. The compactness argument is confined to the
highest derivatives. The strong Cauchy estimates use no weak limit or
external evolution theorem.
-/
open Lean
run_cmd do
  let env ← getEnv
  let main : Array Name := #[
    ``Cusp.Branch.Symmetric.finite_development,
    ``Cusp.Cartesian.localExistence,
    ``Cusp.Cartesian.localExistence.compact_theory,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.UniformTest.shared_lower_collar,
    ``Cusp.StripNorm.UniformTest.shared_center,
    ``Cusp.StripNorm.LowLink.lower_cancel,
    ``Cusp.Cartesian.RightRegular.contDiff,
    ``Cusp.Cartesian.terminal_cusp,
    ``Cusp.Cartesian.ClassicalFlow.lifespan,
    ``Cusp.Cartesian.slab_unique,
    ``Cusp.Cartesian.slab_cone,
    ``Cusp.Cartesian.slab_uniform,
    ``Cusp.Cartesian.slab_low,
    ``Cusp.Reg.mass_cauchy_of_jets,
    ``Cusp.Reg.propagate_band,
    ``Cusp.Reg.System.cone_conditional,
    ``Cusp.Reg.WeakCell,
    ``Cusp.StripNorm.JetDevelopment,
    ``Cusp.StripNorm.LimitSolution,
    ``Cusp.Cartesian.StrongApproximation,
    ``Cusp.Cartesian.CylinderCauchy,
    ``Cusp.Cartesian.SobolevSlab,
    ``Cusp.Reg.bounded_weak_limit_ultrafilter,
    ``Cusp.Reg.bounded_weak_limit,
    ``Cusp.Reg.weak_criterion,
    ``Cusp.Reg.smoothJet_continuous,
    ``Cusp.Reg.uniform_weak_cell,
    ``Cusp.Reg.cellLp_ae,
    ``Cusp.Reg.inSmoothClosure_zero,
    ``Cusp.Reg.inSmoothClosure_jet,
    ``Cusp.Reg.InSmoothClosure.sub,
    ``Cusp.Reg.InSmoothClosure.limit,
    ``Cusp.Reg.InSmoothClosure.separate,
    ``Cusp.Reg.weak_l2_pair,
    ``Cusp.Reg.weak_rows_of_tests,
    ``Cusp.Reg.complete_weak_cell,
    ``Cusp.Reg.weak_derivative_limit,
    ``Cusp.Cartesian.strong_continuity,
    ``Cusp.Reg.uniform_on_iff_diff,
    ``Cusp.Reg.WeakRows.sub,
    ``Cusp.Cartesian.strong_uniform,
    ``Cusp.Cartesian.initial_mass_compare,
    ``Cusp.Cartesian.strong_initial,
    ``Cusp.Cartesian.slab_mass_order,
    ``Cusp.Cartesian.slab_reference_bound,
    ``Cusp.Cartesian.slab_raise,
    ``Cusp.Cartesian.slab_mass_pair,
    ``Cusp.Cartesian.strong_top,
    ``Cusp.Cartesian.strong_coordinate,
    ``Cusp.Cartesian.strong_parts_pair,
    ``Cusp.Cartesian.strong_parts,
    ``Cusp.Cartesian.strong_interpolate,
    ``Cusp.Cartesian.strong_word_sum,
    ``Cusp.Cartesian.strong_induction,
    ``Cusp.Cartesian.strong_volume,
    ``Cusp.Cartesian.strong_tail,
    ``Cusp.Cartesian.strong_exterior,
    ``Cusp.Cartesian.strong_low,
    ``Cusp.Cartesian.strong_comparison,
    ``Cusp.Cartesian.CylinderCauchy.germ,
    ``Cusp.Cartesian.CylinderCauchy.lower,
    ``Cusp.Cartesian.CylinderCauchy.slice,
    ``Cusp.Cartesian.cell_jet_bound,
    ``Cusp.Cartesian.sobolev_slab,
    ``Cusp.Cartesian.strong_prefix,
    ``Cusp.Cartesian.strong_development,
    ``Cusp.Cartesian.jet_trace,
    ``Cusp.Cartesian.jet_slice_extension,
    ``Cusp.Cartesian.jet_gradient,
    ``Cusp.Cartesian.jet_lifespan,
    ``Cusp.Branch.Symmetric.strong_sobolev]
  let checks : Array (Name × Array Name) := #[
    (``Cusp.Branch.Symmetric.strong_order, main),
    (``Cusp.Cartesian.strong_comparison, #[``Cusp.Cartesian.slab_raise,
      ``Cusp.Cartesian.strong_low, ``Cusp.Cartesian.strong_top, ``Cusp.Cartesian.strong_interpolate,
      ``Cusp.Cartesian.strong_parts, ``Cusp.Cartesian.strong_volume, ``Cusp.Cartesian.strong_induction]),
    (``Cusp.Cartesian.jet_lifespan, #[``Cusp.Cartesian.jet_slice_extension,
      ``Cusp.Cartesian.jet_gradient, ``Cusp.Cartesian.ClassicalFlow.lifespan,
      ``Cusp.Cartesian.slab_unique]),
    (``Cusp.Cartesian.strong_uniform, #[``Cusp.Reg.InSmoothClosure.separate,
      ``Cusp.Reg.weak_criterion, ``Cusp.Reg.weak_derivative_limit, ``Cusp.Reg.WeakRows.sub])]
  for (root,names) in checks do
    let (_, result) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in #[``Cusp.Reg.ContinuousDependence, ``Cusp.Cartesian.localDependence,
        ``Cusp.StripNorm.LocalStability, ``Cusp.Branch.Symmetric.sobolev,
        ``Cusp.Cartesian.Problem.sobolev, ``Cusp.Cartesian.Problem.finite_order,
        ``Cusp.Euler.smooth, ``Cusp.Euler.sobolev, ``Cusp.Euler.families] do
      if result.visited.contains n then
        throwError "Unexpected dependence of {root} on {n}"
    if root != ``Cusp.Branch.Symmetric.strong_order then
      for n in #[``Cusp.Cartesian.localExistence, ``Cusp.Reg.CauchyTheory,
          ``Cusp.Cartesian.localTheory, ``Cusp.Branch.Symmetric.finite_development] do
        if result.visited.contains n then
          throwError "Unexpected evolution input to {root} from {n}"
    if root == ``Cusp.Cartesian.jet_lifespan then
      for n in #[``Cusp.StripNorm.PastApproximation, ``Cusp.Cartesian.slab_extensions,
          ``Cusp.StripNorm.ClassicalDevelopment] do
        if result.visited.contains n then
          throwError "Unexpected smooth past for the competitor via {n}"
    if root == ``Cusp.Cartesian.strong_comparison then
      for n in #[``Cusp.Reg.bounded_weak_limit_ultrafilter, ``Cusp.Reg.weak_criterion,
          ``Cusp.Reg.complete_weak_cell] do
        if result.visited.contains n then
          throwError "Unexpected weak limit in the strong estimate via {n}"
    for n in names do
      unless result.visited.contains n do
        throwError "Missing dependency of {root} in its proof: {n}"
      logInfo m!"Checked dependency {n}"
    for n in result.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    logInfo m!"Verified {names.size} dependencies of {root} with {result.axioms}"
