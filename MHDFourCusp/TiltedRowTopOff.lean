import MHDFourCusp.TiltedRowTopCost
import MHDFourCusp.EntranceOffTimeSum

/-!
# Spatial derivatives of the time column at top order

The derivative of J uses only non-time indices. The absolute
value is taken on the sum with its actual word multiplicities.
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

def TopBasis.offCost (b : TopBasis) (n : TopOrder) (T : ℝ) :=
  b.common * (n.N*(n.H*T + T*n.B)) + b.common * (n.N*(T*n.B))

theorem off_uniform (b : TopBasis) (n : TopOrder) (D T : ℝ) :
    ∃ C, 0 ≤ C ∧ UniformFee b n D T C topOffTime := by
  refine ⟨(spatialLetters.card:ℝ)*|b.offCost n T|,by positivity,?_⟩
  intro v hb ho hv α ha
  subst b n
  have r := hv.regular
  have H := entrance_clock_other_joint_fine v.q v.t v.d₀ v.g v.x α v.N v.m
    r.lower r.min r.spacing r.amp r.amp_le r.units r.test r.center
    ha r.time r.valid r.inverse r.state_smooth r.clock_smooth r.slope_smooth r.normalized
    r.lapse_le ((norm_nonneg (v.f.A v.p)).trans r.metric) (v.form_top r)
    r.smooth r.spacing_nonneg hv.slope (fun i _ hi => r.spacing_deriv i hi)
    hv.slope_step hv.intercept_step (fun i _ _ => r.parameter_deriv i)
  let I := spatialLetters.filter (fun i => i ∈ α)
  let Z := 6*v.A₀*(v.testSize*v.S)
  let K := fun i => v.G₀*(α.count i : ℝ)*‖frozenFineCLM v.normalizedCoeff‖
  let f := fun i => v.m ^ (-(4/5:ℝ)) * (Z*((K i*v.H₁*T + K i*T*v.B)*v.S)) +
      v.m ^ (-(3/10:ℝ)) * (Z*(K i*T*v.B*v.S))
  change v.topAbs α (v.topOffTime α) ≤ ∑ i ∈ I, f i at H
  refine H.trans (v.fee_sum (I := I) f r (abs_nonneg _) ?_ (Finset.card_filter_le _ _))
  intro i _
  refine le_trans ?_ (v.fee_abs r (v.basis.offCost v.order T))
  rw [TopBasis.offCost,← fee_add]
  have hB := (norm_nonneg _).trans (r.parameter_deriv i)
  have h₀ := r.spacing_nonneg
  have hT := hv.positive
  have h₁ := mul_le_mul_of_nonneg_right (v.count_top ha i) (by positivity : 0 ≤ v.H₁*T + T*v.B)
  have h₂ := mul_le_mul_of_nonneg_right (v.count_top ha i) (by positivity : 0 ≤ T*v.B)
  unfold f
  apply add_le_add
  · refine le_trans (le_of_eq ?_) (v.charge r (s := -(4/5:ℝ)) le_rfl
      (v.block_factor r) (by positivity) h₁)
    unfold Z K blockFactor
    ring
  · refine le_trans (le_of_eq ?_) (v.charge r (s := -(3/10:ℝ)) (by norm_num)
      (v.block_factor r) (by positivity) h₂)
    unfold Z K blockFactor
    ring

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.off_uniform
