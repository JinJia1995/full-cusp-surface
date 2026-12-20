import CuspFormation
import Lean.Util.CollectAxioms

/-!
Audit the evolution inputs and the two independent roles of comparison.
The finite order proof needs a lower order Cauchy estimate and a zeroth
order uniqueness estimate. The smooth proofs require only the latter.
The local existence hypothesis must not contain a uniqueness statement.
-/
open Lean
run_cmd do
  let env ← getEnv
  let comparison := #[
    ``Cusp.Cartesian.localExistence,
    ``Cusp.Cartesian.localExistence.compact_theory,
    ``Cusp.Cartesian.step_slab,
    ``Cusp.Cartesian.lift_step,
    ``Cusp.Cartesian.lift_trace,
    ``Cusp.Cartesian.slab_gradient_bound,
    ``Cusp.Cartesian.slab_unique,
    ``Cusp.Cartesian.zeroth_current,
    ``Cusp.Reg.coeff_uniform,
    ``Cusp.Reg.column_test,
    ``Cusp.Reg.Cone.late_growth,
    ``Cusp.Reg.Cone.continuous_growth,
    ``Cusp.Reg.Cone.cut_zero,
    ``Cusp.Reg.cell_zero_of_integral_zero,
    ``Cusp.Reg.energy_integral,
    ``Cusp.Cartesian.spatial_pair,
    ``Cusp.Cartesian.ClassicalFlow.agree,
    ``Cusp.Cartesian.slab_trace_eq,
    ``Cusp.Cartesian.ClassicalSlab.enlarge]
  let energy := #[
    ``Cusp.Branch.Symmetric.assemble,
    ``Cusp.Branch.Symmetric.solve,
    ``Cusp.Branch.residual_kernel,
    ``Cusp.Branch.local_branch,
    ``Cusp.Branch.Symmetric.problem,
    ``Cusp.Reg.compact_states,
    ``Cusp.Reg.uniform_restart,
    ``Cusp.Reg.Geometry.solve_before,
    ``Cusp.Reg.Evolution.joined,
    ``Cusp.StripNorm.shared_closure,
    ``Cusp.StripNorm.Window.top_integral,
    ``Cusp.StripNorm.Window.integral_budget,
    ``Cusp.StripNorm.Window.restore_sources,
    ``Cusp.StripNorm.Window.restore_state,
    ``Cusp.StripNorm.Window.low_volume_cost,
    ``Cusp.StripNorm.LowLink.lower_cancel,
    ``Cusp.StripNorm.lower_sources_cancel,
    ``Cusp.StripNorm.UniformTest.shared_lower_collar,
    ``Cusp.StripNorm.UniformTest.shared_center,
    ``Cusp.StripNorm.ChartPatch.top,
    ``Cusp.Cartesian.terminal_cusp,
    ``Cusp.Cartesian.fixed_blowup,
    ``Cusp.Cartesian.no_extension_along]
  let passage := #[
    ``Cusp.Branch.Symmetric.finite_development,
    ``Cusp.Cartesian.WeakPartial.convolve,
    ``Cusp.Cartesian.WeakPerturbation.supported,
    ``Cusp.Cartesian.WeakPerturbation.cylinder_mass,
    ``Cusp.Cartesian.WeakPerturbation.cylinder_trace,
    ``Cusp.Reg.weak_cell_of_jets,
    ``Cusp.Reg.Geometry.initial_completion,
    ``Cusp.Cartesian.slab_system,
    ``Cusp.Cartesian.slab_solves,
    ``Cusp.Cartesian.slab_cone,
    ``Cusp.Reg.System.cone_conditional,
    ``Cusp.Cartesian.box_integral_eq,
    ``Cusp.Cartesian.box_integral_le,
    ``Cusp.Cartesian.slab_mass_le,
    ``Cusp.Cartesian.slab_mass_bound,
    ``Cusp.Cartesian.slab_mass_cauchy,
    ``Cusp.Reg.low_uniform,
    ``Cusp.Cartesian.slab_low,
    ``Cusp.Cartesian.profile_bound,
    ``Cusp.Cartesian.slab_uniform,
    ``Cusp.Cartesian.slab_cauchy,
    ``Cusp.Cartesian.slabDifferential_eq,
    ``Cusp.Cartesian.slabDifferential_cont,
    ``Cusp.Cartesian.slab_jets,
    ``Cusp.Cartesian.slab_comparison,
    ``Cusp.Cartesian.slab_extension,
    ``Cusp.Cartesian.slab_extensions,
    ``Cusp.StripNorm.SliceCauchy.eventually_germ,
    ``Cusp.Cartesian.prefix_comparison,
    ``Cusp.Cartesian.prefix_convergence,
    ``Cusp.StripNorm.values_from_cauchy,
    ``Cusp.StripNorm.jets_from_cauchy,
    ``Cusp.StripNorm.past_family,
    ``Cusp.StripNorm.PastApproximation.converges,
    ``Cusp.StripNorm.PastApproximation.prefix_solution,
    ``Cusp.StripNorm.PastApproximation.solution,
    ``Cusp.StripNorm.PastApproximation.same_limit,
    ``Cusp.StripNorm.PastApproximation.physical_limit,
    ``Cusp.StripNorm.shared_prefix,
    ``Cusp.StripNorm.PastApproximation.representative,
    ``Cusp.StripNorm.ClassicalLimit.conflict,
    ``Cusp.StripNorm.ClassicalLimit.stays,
    ``Cusp.StripNorm.ClassicalDevelopment.unique,
    ``Cusp.StripNorm.path_limit,
    ``Cusp.StripNorm.time_selection,
    ``Cusp.StripNorm.prefix_cylinder,
    ``Cusp.StripNorm.prefix_cusp,
    ``Cusp.Cartesian.closed_derivative,
    ``Cusp.Cartesian.right_box_convex,
    ``Cusp.Cartesian.right_box_mem,
    ``Cusp.Cartesian.right_equation,
    ``Cusp.Cartesian.development_right,
    ``Cusp.Cartesian.RightRegular.contDiff,
    ``Cusp.Cartesian.development_gradient,
    ``Cusp.Cartesian.development_slab,
    ``Cusp.Cartesian.ClassicalFlow.lifespan]
  let smooth := #[
    ``Cusp.Branch.Symmetric.compact_profile,
    ``Cusp.Cartesian.ClassicalFlow.of_smooth,
    ``Cusp.Cartesian.ClassicalFlow.of_terminal]
  let checks : Array (Name × Array Name) := #[
    (``Cusp.Branch.Symmetric.finite_order, comparison ++ energy ++ passage),
    (``Cusp.Branch.Symmetric.compact_smooth, comparison ++ energy ++ smooth ++
      #[``Cusp.Branch.Symmetric.compact_estimates, ``Cusp.Branch.Symmetric.estimates]),
    (``Cusp.Branch.Symmetric.compact_response, comparison ++ energy ++ smooth ++
      #[``Cusp.Branch.Symmetric.response, ``Cusp.Cartesian.family_mass]),
    (``Cusp.Cartesian.ClassicalLifespan.compare, #[``Cusp.Cartesian.RightRegular.flow,
      ``Cusp.Cartesian.RightRegular.contDiff]),
    (``Cusp.Cartesian.localExistence, #[``Cusp.Reg.RegularStep, ``Cusp.StripNorm.SliceBound]),
    (``Cusp.Cartesian.slab_unique, #[``Cusp.Cartesian.zeroth_current,
      ``Cusp.Reg.Cone.continuous_growth, ``Cusp.Reg.Cone.cut_zero]),
    (``Cusp.Cartesian.prefix_convergence, #[``Cusp.Cartesian.slab_comparison,
      ``Cusp.Cartesian.slab_jets, ``Cusp.Reg.System.cone_conditional])]
  for (root, names) in checks do
    let (_, result) := ((Lean.CollectAxioms.collect root).run env).run {}
    for n in #[``Cusp.Reg.ContinuousDependence, ``Cusp.Cartesian.localDependence,
        ``Cusp.StripNorm.LocalStability, ``Cusp.Branch.Symmetric.sobolev,
        ``Cusp.Cartesian.Problem.sobolev, ``Cusp.Cartesian.Problem.finite_order,
        ``Cusp.Euler.smooth, ``Cusp.Euler.sobolev, ``Cusp.Euler.families] do
      if result.visited.contains n then
        throwError "Unexpected dependence of {root} on {n}"
    if root == ``Cusp.Cartesian.localExistence || root == ``Cusp.Cartesian.slab_unique ||
        root == ``Cusp.Cartesian.prefix_convergence then
      for n in #[``Cusp.Reg.CauchyTheory, ``Cusp.Cartesian.localTheory,
          ``Cusp.Cartesian.ClassicalLifespan] do
        if result.visited.contains n then
          throwError "Unexpected evolution input to {root} from {n}"
    if root == ``Cusp.Branch.Symmetric.compact_smooth ||
        root == ``Cusp.Branch.Symmetric.compact_response then
      for n in #[``Cusp.Cartesian.prefix_convergence, ``Cusp.Branch.Symmetric.finite_order] do
        if result.visited.contains n then
          throwError "Unexpected finite order dependency of {root} on {n}"
    for n in names do
      unless result.visited.contains n do
        throwError "Missing dependency of {root} in its proof: {n}"
      logInfo m!"Checked dependency {n}"
    for n in result.axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains n do
        throwError "Unexpected axiom {n}"
    logInfo m!"Verified {names.size} dependencies of {root} with {result.axioms}"
