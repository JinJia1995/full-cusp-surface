import MHDFourCusp.TiltedRowTopCost
import MHDFourCusp.EntranceInteriorHomogeneous
import MHDFourCusp.EntranceTimeFineRemainder

/-!
# Interior, central spatial and signed time remainders

Each term is tested before lowering its power of m. The two
internal factors gain 3/5, while a spatial replacement of the
central time letter gains 3/10. The frozen slope derivative
retains its factor J.
-/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology Set
open PressureRows (Chart Axis Eigen D dy db clockChange)
open Divergence (dt)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

theorem interior_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hc : IsCompact b.K) (hr : ∀ z ∈ b.K, (symbols b.e).RegularAt z)
    (hu : 1 ≤ n.U) (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C topInterior := by
  obtain ⟨C,hC,h⟩ := entrance_interior_homogeneous_pair b.e n.N n.U hc hu hr
  refine ⟨|b.common*(T*C)|,abs_nonneg _,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  obtain ⟨hp,hw⟩ := v.central_weight hn ha
  have H := h v.q v.t v.d₀ v.g v.x α v.m v.ε v.M v.L v.G₀ v.A₀ T
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center hp ha hw r.time
    r.valid r.inverse r.smooth r.state_smooth r.clock_smooth r.slope_smooth
    r.normalized r.low_jets hv.positive hv.branches r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
  change v.topWeight α * |statePair (A v.q v.p) (v.topTest α)
    (frozenFineTest (c v.q v.p) (-(v.g v.x • interior 2 α v.topOperator (gradient v.z) v.x)))| ≤
    v.m ^ (-(2/5:ℝ)) * (6*v.A₀ * (v.testSize*v.S*
      (v.G₀*‖fineTestMap v.normalizedCoeff‖*T*C*v.S))) at H
  rw [← fineTestMap_apply] at H
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  refine le_trans (le_of_eq ?_) (v.charge r (s := -(2/5:ℝ)) (by norm_num)
    (v.fine_factor r) (mul_nonneg hv.positive hC) le_rfl)
  unfold fineFactor
  ring

theorem central_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C topCentral := by
  refine ⟨|b.common*(n.N*‖fine‖*T)|,abs_nonneg _,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  by_cases hi : none ∈ α
  · have H := entrance_central_spatial_pair v.q v.t v.d₀ v.g v.x α v.N v.m
      r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center
      hi (v.central_weight hn ha).2 ha r.time r.valid r.inverse r.smooth r.state_smooth
      r.clock_smooth r.slope_smooth r.normalized hv.central r.lapse_le
      ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
    let E := v.g v.x • (α.count none • step none v.topOperator v.x (v.spatialInput α none))
    change v.topWeight α * |v.topPair α (frozenFineTest (c v.q v.p) E)| ≤
      v.m ^ (-(7/10:ℝ)) * (6*v.A₀ * (v.testSize*v.S*
        ((α.count none : ℝ)*v.G₀*‖frozenFineCLM v.normalizedCoeff‖*‖fine‖*T*v.S))) at H
    rw [← fineTestMap_apply] at H
    refine H.trans (le_trans ?_ (v.fee_abs r _))
    have hs := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (v.count_top ha none) (norm_nonneg fine)) hv.positive
    have ht := hv.positive
    refine le_trans (le_of_eq ?_) (v.charge r (s := -(7/10:ℝ)) (by norm_num)
      (v.block_factor r) (by positivity) hs)
    unfold blockFactor
    ring
  · have hz : v.topCentral α = 0 := by
      simp [topCentral,List.count_eq_zero_of_not_mem hi]
    rw [topAbs,hz,map_zero,abs_zero,mul_zero]
    exact v.fee_nonneg r (abs_nonneg _)

theorem time_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ)
    (hn : 23 ≤ n.N) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C topTime := by
  let C := b.common * (n.N*T*n.B)
  refine ⟨|C+C|,abs_nonneg _,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  have H := entrance_time_fine_remainder_paid v.q v.t v.d₀ v.g v.x α v.N v.m
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center
    (v.central_weight hn ha).1 ha r.time r.valid r.inverse r.state_smooth
    r.clock_smooth r.slope_smooth r.normalized r.lapse_le
    ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r) hv.intercept_step hv.slope_step
    (r.parameter_deriv none)
  let Y := 6*v.A₀ * (v.testSize*v.S*((v.G₀*(α.count none : ℝ)*
    ‖frozenFineCLM v.normalizedCoeff‖*T*v.B)*v.S))
  have hT := hv.positive
  have hB := (norm_nonneg _).trans (r.parameter_deriv none)
  have hs := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.count_top ha none) hT) hB
  change v.topAbs α (v.topTime α) ≤ Y + v.m^(-(1/2:ℝ))*Y at H
  refine H.trans (le_trans ?_ (v.fee_abs r _))
  rw [← fee_add]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (v.charge_zero r (v.block_factor r) (by positivity) hs)
    unfold Y blockFactor
    ring
  · refine le_trans (le_of_eq ?_) (v.charge r (s := -(1/2:ℝ)) (by norm_num)
      (v.block_factor r) (by positivity) hs)
    unfold Y blockFactor
    ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.interior_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.central_uniform
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.time_uniform
