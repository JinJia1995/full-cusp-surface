import MHDFourCusp
import Lean.Util.CollectAxioms

/-!
# Check the dependencies of the formation, ordering, field and velocity results

For each theorem, Lean first traverses the constants in its statement.
It then adds the proof and its dependencies. All common steps must be
new in the second traversal. This excludes both unused imports and
dependencies coming solely from the statement. These intermediate
results describe the current proof. In addition each result follows the
route through either the physical estimates or the explicit derivatives
of a single chart. Revisit the lists if the proof is reorganized.

Audit.lean separately checks all application theorems, including those
outside these transitive closures.
-/

open Lean

run_cmd do
  let common := #[
    ``MHDFourCusp.MHD.General.plane_family,
    ``MHDFourCusp.MHD.General.Comparison.arrival_family,
    ``MHDFourCusp.MHD.General.Comparison.paired_ball_family,
    ``MHDFourCusp.MHD.General.Entry.Sample.Window.supply,
    ``MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_sum,
    ``MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_small_family,
    ``MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.top_rest_flux_family,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.companion_family,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.fine_family,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Periodic.combined,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.combined_family,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.small_exponent_continuous,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.bound_twice,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.cut_prices,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.maximal_paid_fields_on_subcells,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.actual_trial,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.side_envelope,
    ``MHDFourCusp.MHD.GraphVector.FixedWall.uniform_restart_at,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.extend,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.terminal,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.solve,
    ``MHDFourCusp.MHD.General.Comparison.EntranceBall.measure,
    ``MHDFourCusp.MHD.General.Comparison.MeasuredBall.witness,
    ``MHDFourCusp.MHD.General.Comparison.Columns.exclusion,
    ``MHDFourCusp.MHD.General.Comparison.Witness.roof_result,
    ``MHDFourCusp.MHD.General.Comparison.Witness.first_slice,
    ``MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.signed_profile_limit_at,
    ``MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.gradient_given_at,
    ``MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.physical_coefficient,
    ``MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.higher_limit_at,
    ``MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.BranchIncomingAt.contact,
    ``MHDFourCusp.MHD.General.Comparison.incoming_family,
    ``MHDFourCusp.MHD.General.Comparison.SliceWitnessBall.formation,
    ``MHDFourCusp.MHD.General.formation_uniform,
    ``MHDFourCusp.MHD.General.Comparison.UniformBounds.trace,
    ``MHDFourCusp.MHD.General.Comparison.UniformBounds.gradient,
  ]
  let physical := #[
    ``MHDFourCusp.MHD.General.Comparison.IncomingSurface.physical_limits,
    ``MHDFourCusp.MHD.General.Comparison.FormationBall.physical,
  ]
  let chart := #[
    ``MHDFourCusp.MHD.General.Comparison.along_label,
    ``MHDFourCusp.MHD.General.Comparison.pressure_ray,
    ``MHDFourCusp.MHD.General.Comparison.pressure_window,
    ``MHDFourCusp.MHD.General.Comparison.cubic_profile,
    ``MHDFourCusp.MHD.General.Comparison.CubicProfile.of_eq,
    ``MHDFourCusp.MHD.General.Comparison.recover_cubic,
    ``MHDFourCusp.MHD.General.Comparison.TraceEstimate.sharp,
    ``MHDFourCusp.MHD.General.Comparison.residue_rank,
    ``MHDFourCusp.MHD.General.Comparison.contact_law,
    ``MHDFourCusp.MHD.General.Comparison.contact_speed,
    ``MHDFourCusp.MHD.General.Comparison.contact_jet,
    ``MHDFourCusp.MHD.General.Comparison.IncomingSurface.physical_chart,
    ``MHDFourCusp.MHD.General.Comparison.FormationBall.charts,
  ]
  let orderRoots := #[
    ``MHDFourCusp.MHD.General.Prescribed.formation_orders,
    ``MHDFourCusp.MHD.General.Prescribed.formation_permutations,
  ]
  let orderSteps := #[
    ``MHDFourCusp.MHD.General.Prescribed.Layout.uniform,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.jets,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.resolve,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.ball,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.surfaces,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.space_gap,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Resolved.time_gap,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.solution,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.balls,
    ``MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked,
    ``MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked_iff,
    ``MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.first_slice,
    ``MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.ranked_first,
    ``MHDFourCusp.MHD.General.Prescribed.location_of_expansion,
    ``MHDFourCusp.MHD.General.Prescribed.gap_error,
    ``MHDFourCusp.MHD.General.Prescribed.place_error,
  ]
  -- The initial test also occurs in the definition of the predicted times.
  let orderData := #[
    ``MHDFourCusp.MHD.General.Prescribed.actual_row,
    ``MHDFourCusp.MHD.General.Prescribed.response_self,
    ``MHDFourCusp.MHD.General.Prescribed.response_other,
    ``MHDFourCusp.MHD.General.Prescribed.slope_range,
    ``MHDFourCusp.MHD.General.Prescribed.slope_strict,
    ``MHDFourCusp.MHD.General.Prescribed.slope_curvature,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.initial,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.second_center,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.strict,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.pressure_fixed,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.velocity_fixed,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.pairs,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.pair_support,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.zero_pair,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.leading,
    ``MHDFourCusp.MHD.General.Prescribed.Layout.shift_continuous,
  ]
  let fieldRoots := #[
    ``MHDFourCusp.MHD.General.SingleBump.transition_compact,
    ``MHDFourCusp.MHD.General.SingleBump.formation_field_uniform,
    ``MHDFourCusp.MHD.General.SingleBump.formation_field,
    ``MHDFourCusp.MHD.General.SingleBump.formation_explicit,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.formation_remote,
  ]
  let fieldSteps := #[
    ``MHDFourCusp.MHD.General.SingleBump.weight_difference,
    ``MHDFourCusp.MHD.General.SingleBump.time_difference,
    ``MHDFourCusp.MHD.General.SingleBump.field_gap,
    ``MHDFourCusp.MHD.General.SingleBump.fast_before,
    ``MHDFourCusp.MHD.General.SingleBump.slow_before,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.offset,
    ``MHDFourCusp.MHD.General.SingleBump.shift_continuous,
    ``MHDFourCusp.MHD.General.SingleBump.estimate,
    ``MHDFourCusp.MHD.General.SingleBump.BranchGaps.first,
    ``MHDFourCusp.MHD.General.SingleBump.locate,
    ``MHDFourCusp.MHD.General.SingleBump.ball,
    ``MHDFourCusp.MHD.General.SingleBump.formation_compact,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.reverse_V₂,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.reverse_Q,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.shift_exchange,
    ``MHDFourCusp.MHD.General.SingleBump.difference_derivative,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.first_correction,
    ``MHDFourCusp.MHD.General.SingleBump.recenter,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.pair,
    ``MHDFourCusp.MHD.General.SingleBump.extrema,
    ``MHDFourCusp.MHD.General.SingleBump.earlier,
    ``MHDFourCusp.MHD.General.SingleBump.transition,
    ``MHDFourCusp.MHD.General.SingleBump.shift_jets,
    ``MHDFourCusp.MHD.General.SingleBump.displacement_jets,
    ``MHDFourCusp.MHD.General.SingleBump.common_slope,
    ``MHDFourCusp.MHD.General.SingleBump.common_transition,
  ]
  let fieldData := #[
    ``MHDFourCusp.MHD.General.SingleBump.root_zero,
    ``MHDFourCusp.MHD.General.SingleBump.critical_bounds,
    ``MHDFourCusp.MHD.General.SingleBump.critical_mem,
    ``MHDFourCusp.MHD.General.SingleBump.fast_c,
    ``MHDFourCusp.MHD.General.SingleBump.slow_c,
    ``MHDFourCusp.MHD.General.SingleBump.genuine_weight,
    ``MHDFourCusp.MHD.General.SingleBump.ratio_space,
    ``MHDFourCusp.MHD.General.SingleBump.pressure_projection,
    ``MHDFourCusp.MHD.General.SingleBump.projected_slope,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.minimizer,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.curvature,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.rate_eq,
    ``MHDFourCusp.MHD.General.SingleBump.position_gap,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.separated,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.initial,
  ]
  let fieldInteraction := #[
    ``MHDFourCusp.MHD.General.SingleBump.action_twice,
    ``MHDFourCusp.MHD.General.SingleBump.row_identity,
    ``MHDFourCusp.MHD.General.SingleBump.second_identity,
    ``MHDFourCusp.MHD.General.SingleBump.fixed_hessian,
    ``MHDFourCusp.MHD.General.SingleBump.dCol_eq,
    ``MHDFourCusp.MHD.General.SingleBump.moving_derivative,
    ``MHDFourCusp.MHD.General.SingleBump.self_interaction,
    ``MHDFourCusp.MHD.General.SingleBump.quadratic_eq,
    ``MHDFourCusp.MHD.General.SingleBump.reciprocal_range,
    ``MHDFourCusp.MHD.General.SingleBump.checks_L,
    ``MHDFourCusp.MHD.General.SingleBump.table_fast,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.cross_self,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.cancel_all,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.V₂_eq,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.Q_eq,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.sigma_eq,
    ``MHDFourCusp.MHD.General.SingleBump.Pair.critical,
    ``MHDFourCusp.MHD.General.SingleBump.Transition.at_critical,
    ``MHDFourCusp.MHD.General.SingleBump.BallWith.improve,
  ]
  let fieldVariation := #[
    ``MHDFourCusp.MHD.General.SingleBump.table_slow,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.cross_bound,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.weighted,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.obstruction,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.negative,
    ``MHDFourCusp.MHD.General.SingleBump.Shape.ν_pos,
    ``MHDFourCusp.MHD.General.SingleBump.time_margin,
    ``MHDFourCusp.MHD.General.SingleBump.regimes,
    ``MHDFourCusp.MHD.General.SingleBump.orders,
    ``MHDFourCusp.MHD.General.SingleBump.order_threshold,
  ]
  let fieldQuadrature := #[
    ``MHDFourCusp.MHD.General.SingleBump.exp_error,
    ``MHDFourCusp.MHD.General.SingleBump.Enclosure.segment,
    ``MHDFourCusp.MHD.General.SingleBump.bump_power,
    ``MHDFourCusp.MHD.General.SingleBump.cell_bounds,
    ``MHDFourCusp.MHD.General.SingleBump.integral_bracket,
    ``MHDFourCusp.MHD.General.SingleBump.cross_interval,
    ``MHDFourCusp.MHD.General.SingleBump.integral_1,
    ``MHDFourCusp.MHD.General.SingleBump.integral_2,
    ``MHDFourCusp.MHD.General.SingleBump.integral_3,
    ``MHDFourCusp.MHD.General.SingleBump.integral_4,
    ``MHDFourCusp.MHD.General.SingleBump.integral_5,
    ``MHDFourCusp.MHD.General.SingleBump.integral_6,
    ``MHDFourCusp.MHD.General.SingleBump.shift_bounds,
  ]
  let fieldNumbers := #[
    ``MHDFourCusp.MHD.General.SingleBump.root_iff,
    ``MHDFourCusp.MHD.General.SingleBump.bump_tail,
    ``MHDFourCusp.MHD.General.SingleBump.formation_field_bump,
    ``MHDFourCusp.MHD.General.SingleBump.conversion_bounds,
    ``MHDFourCusp.MHD.General.SingleBump.displacement_interval,
    ``MHDFourCusp.MHD.General.SingleBump.bump_numbers,
    ``MHDFourCusp.MHD.General.SingleBump.drift_mem,
    ``MHDFourCusp.MHD.General.SingleBump.explicit_orders,
  ]
  let fieldRemote := #[
    ``MHDFourCusp.MHD.General.SingleBump.Remote.same_jets,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.jets,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.ordinary_five,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.along_ordinary,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.along_ratio,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.extra_eq,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.matched_crossing,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.fast_sum,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.slow_sum,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.energy_strict,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.shift,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.signs,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.signal_zero,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.time_distance,
    ``MHDFourCusp.MHD.General.SingleBump.Remote.compare,
  ]
  let peakRoots := #[
    ``MHDFourCusp.MHD.General.OnePeak.formation_fixed,
    ``MHDFourCusp.MHD.General.OnePeak.formation_offsets,
    ``MHDFourCusp.MHD.General.OnePeak.formation_small,
    ``MHDFourCusp.MHD.General.OnePeak.formation_ten,
    ``MHDFourCusp.MHD.General.OnePeak.formation_near,
    ``MHDFourCusp.MHD.General.OnePeak.formation_below,
  ]
  let peakSteps := #[
    ``MHDFourCusp.MHD.General.OnePeak.Hc_pos,
    ``MHDFourCusp.MHD.General.OnePeak.τ₀_pos,
    ``MHDFourCusp.MHD.General.OnePeak.weight_eq,
    ``MHDFourCusp.MHD.General.OnePeak.μ_fast,
    ``MHDFourCusp.MHD.General.OnePeak.μ_slow,
    ``MHDFourCusp.MHD.General.OnePeak.speed,
    ``MHDFourCusp.MHD.General.OnePeak.origin,
    ``MHDFourCusp.MHD.General.OnePeak.peak_pos,
    ``MHDFourCusp.MHD.General.OnePeak.curvature_pos,
    ``MHDFourCusp.MHD.General.OnePeak.projected,
    ``MHDFourCusp.MHD.General.OnePeak.compression_eq,
    ``MHDFourCusp.MHD.General.OnePeak.minimum,
    ``MHDFourCusp.MHD.General.OnePeak.value,
    ``MHDFourCusp.MHD.General.OnePeak.curvature_eq,
    ``MHDFourCusp.MHD.General.OnePeak.remainder,
    ``MHDFourCusp.MHD.General.OnePeak.taylor_at,
    ``MHDFourCusp.MHD.General.OnePeak.pair_small,
    ``MHDFourCusp.MHD.General.OnePeak.separation,
    ``MHDFourCusp.MHD.General.OnePeak.stable,
    ``MHDFourCusp.MHD.General.OnePeak.min_le,
    ``MHDFourCusp.MHD.General.OnePeak.right_interval,
    ``MHDFourCusp.MHD.General.OnePeak.shift_origin,
    ``MHDFourCusp.MHD.General.OnePeak.Result.add,
    ``MHDFourCusp.MHD.General.OnePeak.timed,
    ``MHDFourCusp.MHD.General.OnePeak.result_family,
  ]
  let peakConstruct := #[
    ``MHDFourCusp.MHD.General.OnePeak.Local.compact,
    ``MHDFourCusp.MHD.General.OnePeak.Local.plane,
    ``MHDFourCusp.MHD.General.OnePeak.Local.support,
    ``MHDFourCusp.MHD.General.OnePeak.q_range,
    ``MHDFourCusp.MHD.General.OnePeak.local_join,
    ``MHDFourCusp.MHD.General.OnePeak.join_right,
    ``MHDFourCusp.MHD.General.OnePeak.join_left,
    ``MHDFourCusp.MHD.General.OnePeak.tilt_local,
    ``MHDFourCusp.MHD.General.OnePeak.height_local,
    ``MHDFourCusp.MHD.General.OnePeak.quadratic_deriv,
    ``MHDFourCusp.MHD.General.OnePeak.linear_deriv,
    ``MHDFourCusp.MHD.General.OnePeak.tilt_deriv,
    ``MHDFourCusp.MHD.General.OnePeak.height_deriv,
    ``MHDFourCusp.MHD.General.OnePeak.path_local,
    ``MHDFourCusp.MHD.General.OnePeak.path_zero,
    ``MHDFourCusp.MHD.General.OnePeak.path_deriv,
    ``MHDFourCusp.MHD.General.OnePeak.Local.bound,
    ``MHDFourCusp.MHD.General.OnePeak.path_iterated,
    ``MHDFourCusp.MHD.General.OnePeak.path_small,
    ``MHDFourCusp.MHD.General.OnePeak.path_jets,
    ``MHDFourCusp.MHD.General.OnePeak.complete_square,
    ``MHDFourCusp.MHD.General.OnePeak.shift_bound,
    ``MHDFourCusp.MHD.General.OnePeak.compare_min,
    ``MHDFourCusp.MHD.General.OnePeak.velocity_local,
    ``MHDFourCusp.MHD.General.OnePeak.local_model,
    ``MHDFourCusp.MHD.General.OnePeak.estimate,
    ``MHDFourCusp.MHD.General.OnePeak.invert,
    ``MHDFourCusp.MHD.General.OnePeak.Control.increase,
    ``MHDFourCusp.MHD.General.OnePeak.control_one,
    ``MHDFourCusp.MHD.General.OnePeak.positive_max,
    ``MHDFourCusp.MHD.General.OnePeak.family,
    ``MHDFourCusp.MHD.General.OnePeak.smooth_bound,
    ``MHDFourCusp.MHD.General.OnePeak.average_bound,
    ``MHDFourCusp.MHD.General.OnePeak.profile_param,
    ``MHDFourCusp.MHD.General.OnePeak.value_param,
    ``MHDFourCusp.MHD.General.OnePeak.deriv_param,
    ``MHDFourCusp.MHD.General.OnePeak.projection_param,
    ``MHDFourCusp.MHD.General.OnePeak.wave_param,
    ``MHDFourCusp.MHD.General.OnePeak.spacing_param,
    ``MHDFourCusp.MHD.General.OnePeak.source_smooth,
    ``MHDFourCusp.MHD.General.OnePeak.local_smooth,
    ``MHDFourCusp.MHD.General.OnePeak.kernel_smooth,
    ``MHDFourCusp.MHD.General.OnePeak.source_cont,
    ``MHDFourCusp.MHD.General.OnePeak.rearrange,
    ``MHDFourCusp.MHD.General.OnePeak.kernel_eq,
    ``MHDFourCusp.MHD.General.OnePeak.correction_bound,
    ``MHDFourCusp.MHD.General.OnePeak.Control.distance,
    ``MHDFourCusp.MHD.General.OnePeak.control_shift,
    ``MHDFourCusp.MHD.General.OnePeak.combined,
    ``MHDFourCusp.MHD.General.OnePeak.formation_path,
    ``MHDFourCusp.MHD.General.OnePeak.formula_eq,
    ``MHDFourCusp.MHD.General.OnePeak.solve_two,
    ``MHDFourCusp.MHD.General.OnePeak.same_onset,
    ``MHDFourCusp.MHD.General.OnePeak.offset_formula,
    ``MHDFourCusp.MHD.General.OnePeak.targets,
    ``MHDFourCusp.MHD.General.OnePeak.before,
    ``MHDFourCusp.MHD.General.OnePeak.speed_gap,
  ]
  let peakFixed := #[
    ``MHDFourCusp.MHD.General.OnePeak.fixed_size,
    ``MHDFourCusp.MHD.General.OnePeak.fixed_order,
    ``MHDFourCusp.MHD.General.OnePeak.step,
  ]
  let peakOffsets := #[
    ``MHDFourCusp.MHD.General.OnePeak.subtract_shift,
    ``MHDFourCusp.MHD.General.OnePeak.small_sqrt,
    ``MHDFourCusp.MHD.General.OnePeak.bounded_times,
    ``MHDFourCusp.MHD.General.OnePeak.physical_velocity,
  ]
  let peakSmall := #[
    ``MHDFourCusp.MHD.General.OnePeak.formation_offsets,
    ``MHDFourCusp.MHD.General.OnePeak.step,
    ``MHDFourCusp.MHD.General.OnePeak.Bounded.ranked,
  ]
  let peakAttain := #[
    ``MHDFourCusp.MHD.General.OnePeak.formation_offsets,
    ``MHDFourCusp.MHD.General.OnePeak.count_keys,
    ``MHDFourCusp.MHD.General.OnePeak.Sequence4.injective,
    ``MHDFourCusp.MHD.General.OnePeak.Five.injective,
    ``MHDFourCusp.MHD.General.OnePeak.decode_encode,
    ``MHDFourCusp.MHD.General.OnePeak.ten_count,
    ``MHDFourCusp.MHD.General.OnePeak.Sequence4.preserves,
    ``MHDFourCusp.MHD.General.OnePeak.place_balanced,
    ``MHDFourCusp.MHD.General.OnePeak.Five.examples,
    ``MHDFourCusp.MHD.General.OnePeak.Ten.examples,
    ``MHDFourCusp.MHD.General.OnePeak.Local.scaled,
    ``MHDFourCusp.MHD.General.OnePeak.Local.below,
    ``MHDFourCusp.MHD.General.OnePeak.Balanced.reverse,
  ]
  let peakNear := #[
    ``MHDFourCusp.MHD.General.OnePeak.μ_pos,
    ``MHDFourCusp.MHD.General.OnePeak.response_pos,
    ``MHDFourCusp.MHD.General.OnePeak.uniform_zero,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.eval,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.low,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.compact,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.support,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.pullback,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.pair_jets,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.jet_off,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.small_at_zero,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.small,
    ``MHDFourCusp.MHD.General.OnePeak.confine,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.tests,
    ``MHDFourCusp.MHD.General.OnePeak.correction_zero,
    ``MHDFourCusp.MHD.General.OnePeak.SmoothFamily.correction,
    ``MHDFourCusp.MHD.General.OnePeak.Small.value,
    ``MHDFourCusp.MHD.General.OnePeak.Small.slope,
    ``MHDFourCusp.MHD.General.OnePeak.Small.lip,
    ``MHDFourCusp.MHD.General.OnePeak.Small.weighted,
    ``MHDFourCusp.MHD.General.OnePeak.rate_range,
    ``MHDFourCusp.MHD.General.OnePeak.square_bound,
    ``MHDFourCusp.MHD.General.OnePeak.variation_rate,
    ``MHDFourCusp.MHD.General.OnePeak.variation_time,
    ``MHDFourCusp.MHD.General.OnePeak.first_bound,
    ``MHDFourCusp.MHD.General.OnePeak.estimate_timing,
    ``MHDFourCusp.MHD.General.OnePeak.choose_size,
  ]
  let peakBelow := #[
    ``MHDFourCusp.MHD.General.OnePeak.speed_gap,
    ``MHDFourCusp.MHD.General.OnePeak.step,
    ``MHDFourCusp.MHD.General.OnePeak.Balanced.reverse,
    ``MHDFourCusp.MHD.General.OnePeak.formation_near,
    ``MHDFourCusp.MHD.General.OnePeak.Five.transfer,
    ``MHDFourCusp.MHD.General.OnePeak.Preserves.reflect,
    ``MHDFourCusp.MHD.General.OnePeak.Preserves.injective,
    ``MHDFourCusp.MHD.General.OnePeak.Balanced.nested,
    ``MHDFourCusp.MHD.General.OnePeak.Balanced.five,
    ``MHDFourCusp.MHD.General.OnePeak.Balanced.classify,
    ``MHDFourCusp.MHD.General.OnePeak.fast_shift,
    ``MHDFourCusp.MHD.General.OnePeak.slow_shift,
    ``MHDFourCusp.MHD.General.OnePeak.predicted_balance,
    ``MHDFourCusp.MHD.General.OnePeak.NearTimes.pair,
    ``MHDFourCusp.MHD.General.OnePeak.NearTimes.relation,
    ``MHDFourCusp.MHD.General.OnePeak.Successive.gap,
    ``MHDFourCusp.MHD.General.OnePeak.NearTimes.listed,
    ``MHDFourCusp.MHD.General.OnePeak.NearTimes.opposites,
    ``MHDFourCusp.MHD.General.OnePeak.Successive.excludes,
    ``MHDFourCusp.MHD.General.OnePeak.Small.cancel,
    ``MHDFourCusp.MHD.General.OnePeak.Small.weaken,
    ``MHDFourCusp.MHD.General.OnePeak.NearTimes.obstruction,
    ``MHDFourCusp.MHD.General.OnePeak.defect_size,
  ]
  let chartRoots := #[
    ``MHDFourCusp.MHD.General.charts_example,
    ``MHDFourCusp.MHD.General.charts_from_minima,
    ``MHDFourCusp.MHD.General.charts_uniform,
  ] ++ orderRoots ++ fieldRoots ++ peakRoots
  let roots := #[
    ``MHDFourCusp.MHD.General.formation_example,
    ``MHDFourCusp.MHD.General.formation_from_minima,
    ``MHDFourCusp.MHD.General.uniform_from_minima,
    ``MHDFourCusp.MHD.General.formation_cross_wave,
    ``MHDFourCusp.MHD.General.formation_paired
  ] ++ chartRoots
  let allowed : Array Name := #[``propext, ``Quot.sound, ``Classical.choice]
  let env ← getEnv
  let mut theorems := #[]
  for modName in env.header.moduleNames, dat in env.header.moduleData do
    if (Name.mkSimple "MHDFourCusp").isPrefixOf modName then
      for decl in dat.constants do
        if let .thmInfo info := decl then
          theorems := theorems.push info.name
  for name in roots ++ common ++ chart ++ physical ++ orderSteps ++ orderData ++
      fieldSteps ++ fieldData ++ fieldInteraction ++ fieldVariation ++ fieldQuadrature ++
      fieldNumbers ++ fieldRemote ++ peakSteps ++ peakConstruct ++ peakFixed ++ peakOffsets ++
      peakSmall ++ peakAttain ++ peakNear ++ peakBelow do
    unless theorems.contains name do
      throwError "Expected an application theorem {name}"
  for root in roots do
    let route := if chartRoots.contains root then chart else physical
    let required := common ++ route
    let info ← getConstInfo root
    let (_, signature) := ((info.type.getUsedConstants.forM CollectAxioms.collect).run env).run {}
    let inStatement := required.filter fun n => signature.visited.contains n
    unless inStatement.isEmpty do
      throwError "The statement of {root} already references {inStatement}"
    let (_, state) := ((CollectAxioms.collect root).run env).run signature
    let extra := state.axioms.filter fun n => !allowed.contains n
    unless extra.isEmpty do
      throwError "{root} uses additional axioms {extra}"
    let missing := required.filter fun n => !state.visited.contains n
    unless missing.isEmpty do
      throwError "The path from {root} no longer includes {missing}"
    if root == ``MHDFourCusp.MHD.General.formation_cross_wave then
      for step in #[``MHDFourCusp.MHD.General.formation_example,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.power_mem_ball,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_ray,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.wave_changes,
          ``MHDFourCusp.MHD.General.Comparison.CompleteSlice.only_seven] do
        unless state.visited.contains step do
          throwError "The strictly ordered wave example no longer uses {step}"
    if root == ``MHDFourCusp.MHD.General.formation_paired then
      for step in #[``MHDFourCusp.MHD.General.uniform_from_minima,
          ``MHDFourCusp.MHD.General.EqualRates.formation,
          ``MHDFourCusp.MHD.General.EqualRates.projection_weighted,
          ``MHDFourCusp.MHD.General.EqualRates.leading,
          ``MHDFourCusp.MHD.General.EqualRates.symmetric_wave,
          ``MHDFourCusp.MHD.General.EqualRates.reverse_direction,
          ``MHDFourCusp.MHD.General.EqualRates.matched,
          ``MHDFourCusp.MHD.General.EqualRates.first_large,
          ``MHDFourCusp.MHD.General.EqualRates.identify,
          ``MHDFourCusp.MHD.General.Parity.equations,
          ``MHDFourCusp.MHD.General.Parity.reflected_eq,
          ``MHDFourCusp.MHD.General.Parity.opposite_pole,
          ``MHDFourCusp.MHD.General.Parity.opposite_sign,
          ``MHDFourCusp.MHD.General.Parity.partner,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.power_mem_ball,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_ray,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_div,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.symmetricWave_changes] do
        unless state.visited.contains step do
          throwError "The simultaneous contact example no longer uses {step}"
    if orderRoots.contains root then
      for step in orderSteps do
        unless state.visited.contains step && !signature.visited.contains step do
          throwError "Expected {step} in the additional proof dependencies of {root}"
      for step in orderData do
        unless state.visited.contains step do
          throwError "Missing input or estimate {step} for {root}"
      let extraSteps := if root == ``MHDFourCusp.MHD.General.Prescribed.formation_orders then
        #[
          ``MHDFourCusp.MHD.General.Prescribed.layout_exists,
          ``MHDFourCusp.MHD.General.Prescribed.prescribed_orders,
          ``MHDFourCusp.MHD.General.Prescribed.SurfaceOrder.increase_margin,
          ``MHDFourCusp.MHD.General.Prescribed.Layout.Realizes.increase_margin,
          ``MHDFourCusp.MHD.General.Prescribed.Strict.delta_pos,
        ]
      else
        #[
          ``MHDFourCusp.MHD.General.Prescribed.all_orders,
          ``MHDFourCusp.MHD.General.Prescribed.rank_count,
          ``MHDFourCusp.MHD.General.Prescribed.grid_strict,
          ``MHDFourCusp.MHD.General.Prescribed.grid_delta,
          ``MHDFourCusp.MHD.General.Prescribed.choice_balls,
          ``MHDFourCusp.MHD.General.Prescribed.wave_threshold,
          ``MHDFourCusp.MHD.General.Prescribed.wave_pressure,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.power_mem_ball,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_ray,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.wave_changes,
          ``MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_supported,
        ]
      for step in extraSteps do
        unless state.visited.contains step && !signature.visited.contains step do
          throwError "Expected {step} in the proof of {root}"
      logInfo m!"Order comparison for {root}: {orderSteps.size} shared proof steps, {orderData.size} input checks and {extraSteps.size} case-specific steps."
    if fieldRoots.contains root then
      for step in fieldData do
        unless state.visited.contains step do
          throwError "Missing field or profile calculation {step} for {root}"
      let mut calculations := fieldSteps
      if root != ``MHDFourCusp.MHD.General.SingleBump.transition_compact then
        calculations := calculations ++ fieldInteraction
        if root == ``MHDFourCusp.MHD.General.SingleBump.Remote.formation_remote then
          calculations := calculations ++ fieldQuadrature ++ fieldRemote
        else
          calculations := calculations ++ fieldVariation
          if root == ``MHDFourCusp.MHD.General.SingleBump.formation_explicit then
            calculations := calculations ++ fieldQuadrature ++ fieldNumbers
      for step in calculations do
        unless state.visited.contains step && !signature.visited.contains step do
          throwError "Expected calculation {step} in the proof of {root}"
      logInfo m!"Field comparison for {root}: {fieldData.size} input checks and {calculations.size} proof steps."
    if peakRoots.contains root then
      let mut steps := peakSteps
      if root == ``MHDFourCusp.MHD.General.OnePeak.formation_near ||
          root == ``MHDFourCusp.MHD.General.OnePeak.formation_below then
        steps := steps ++ peakNear
        if root == ``MHDFourCusp.MHD.General.OnePeak.formation_below then
          steps := steps ++ peakBelow
      else
        steps := steps ++ peakConstruct
        if root == ``MHDFourCusp.MHD.General.OnePeak.formation_fixed then
          steps := steps ++ peakFixed
        else
          steps := steps ++ peakOffsets
          if root == ``MHDFourCusp.MHD.General.OnePeak.formation_small then
            steps := steps ++ peakSmall
          if root == ``MHDFourCusp.MHD.General.OnePeak.formation_ten then
            steps := steps ++ peakAttain
      for step in steps do
        unless state.visited.contains step && !signature.visited.contains step do
          throwError "Expected velocity calculation {step} in the proof of {root}"
      logInfo m!"One-peak comparison for {root}: {steps.size} proof steps."
    let used := theorems.filter fun n => state.visited.contains n
    let distinct := used.foldl (fun (s : Std.HashSet Name) n => s.insert n) {}
    let inProof := distinct.toArray.filter fun n => n != root && !signature.visited.contains n
    logInfo m!"{root} reaches {used.size} entries with {distinct.size} distinct application theorem names. Adding the proof reaches {inProof.size} further theorems including all {common.size} common results and {route.size} additional steps. Axioms {state.axioms}."
