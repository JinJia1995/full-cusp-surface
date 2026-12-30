import MHDFourCusp.TiltedRowSpacing
import MHDFourCusp.TiltedJointPlan

/-!
# Joint estimate for the native lower equation

The physical input is paid before the final normal matrix. The
unweighted lower mass is used there and only there. The remaining
time inputs of spatial singletons are paired with the weak test
column and cost m^(-4/5) times the squared scaled size.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
open Cusp Filter Topology
open PressureRows (Axis)
open PressureEnergy (Fields)
open Recovery.Product
open scoped ContDiff

variable (d : NativeData)

theorem input_bound (h : d.Regular) (α : Word) (hα : α ∈ d.I) :
    d.u α * ‖d.E α‖ ≤ d.mainCost * (Real.sqrt d.H₀ + d.S) := by
  obtain ⟨hα₀,hα₁,_⟩ := d.orders hα
  let b := c d.q d.p
  let T := lowerWordCost d.M d.L * (Real.sqrt d.H₀ + d.S) / d.ε
  let A := normalizedSource d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α d.ε
  let C := rowSourceCost (d.N-1) d.U d.CF d.CO d.P₀ d.Γ d.K₂ d.B
  have hP := zero_le_one.trans h.physical.one
  have hT : 0 ≤ T := by
    have he := h.amp
    have hS := d.S_nonneg
    unfold T lowerWordCost
    positivity
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hzT : Tame (d.N-1) d.m T d.U d.zN d.x :=
    entrance_lower_state_tame d.q d.t d.d₀ d.g d.cut d.ν d.x d.N d.m
      h.lower h.amp h.amp_le h.units h.test h.center h.low_one h.time h.spacing
      h.valid h.inverse h.state_smooth h.speed h.tilt h.drift h.multiplier h.low_jets
  have hΓ : 0 ≤ d.Γ :=
    (norm_nonneg (jet [] (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) none)) d.x)).trans
        (h.branches none [] (by simp))
  have hbound : d.u α * ‖A‖ ≤ C*(d.ε*T) :=
    row_source_bound d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α (d.N-1)
      h.lower (h.min.trans h.spacing) hT h.amp.le h.amp_le (zero_le_one.trans h.low_one)
      ((norm_nonneg (clockMaskCLM none)).trans (h.mask none)) hΓ
      ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
      ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
      hα₀ hα₁ h.clock_smooth h.lapse.ne' h.slope_smooth hz h.normalized.self_of_nhds
      h.center h.composition hzT h.mask h.branches h.op_deriv (fun i _ => h.parameter_deriv i)
  have heq : d.E α = lowerSpatialPre b A :=
    physical_source_units b d.q d.e d.t d.d₀ d.g d.x α d.ε h.amp h.units h.smooth
      h.state_smooth h.clock_smooth h.lapse.ne' h.slope_smooth h.normalized
  have hpre := row_pre_norm b d.P hP h.physical.C
  have hε : d.ε*T = lowerWordCost d.M d.L * (Real.sqrt d.H₀ + d.S) := by
    unfold T
    exact mul_div_cancel₀ _ h.amp.ne'
  calc
    _ ≤ d.u α * ((1+2*d.P) * ‖A‖) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left (((lowerSpatialPre b).le_opNorm A).trans
        (mul_le_mul_of_nonneg_right hpre (norm_nonneg _))) (d.u_pos h α).le
    _ = (1+2*d.P) * (d.u α * ‖A‖) := by ring
    _ ≤ (1+2*d.P) * (C*(d.ε*T)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [hε]; unfold C mainCost; ring

theorem native_split_bound (h : d.Regular) :
    d.total ≤ d.f.lowerImageWork d.p d.a d.I d.u d.Z (fun α => d.g d.x • d.E α) +
      ∑ α ∈ d.I, (d.u α)^2 * |d.spacing α| := by
  let main := fun α => lowerWork d.G (d.W α) d.p d.a
    (d.f.M d.p (d.g d.x • d.E α))
  have hm : d.f.lowerImageWork d.p d.a d.I d.u d.Z (fun α => d.g d.x • d.E α) =
      ∑ α ∈ d.I, (d.u α)^2 * |main α| := by
    unfold Fields.lowerImageWork
    apply Finset.sum_congr rfl
    intro α _
    unfold main
    rw [lowerWork_apply] <;> rfl
  rw [hm,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α hα => ?_
  have he : nativeRow d.G (d.W α) d.p d.a (d.g d.x) = main α - d.spacing α :=
    native_row_eq d.q d.t d.d₀ d.g d.cut d.ν d.x α h.time h.normal h.side h.clock
      h.valid h.inverse h.smooth h.state_smooth h.clock_smooth h.slope_smooth (h.word_diff α hα)
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)

/-- The two shares may be set separately. The smallness condition
involves only coefficient constants, the multiplier and the amplitude. -/
theorem native_paid (h : d.Regular) {τ η c : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η)
    (hr : c * d.g d.x * d.ε ≤ d.r) (hd : 0 < d.f.m' d.p)
    (hsmall : 6 * ‖d.f.A d.p‖ * d.squaredCost * d.R ≤ τ*η*c*d.ε*d.f.m' d.p) :
    d.total ≤ (τ*d.g d.x*d.f.m' d.p)*d.Q₀ + (η*d.r)*d.V +
      (η*c*d.g d.x*d.ε)*d.S^2 + d.m ^ (-(4/5:ℝ))*d.errorCost*d.S^2 := by
  obtain ⟨hV,hHV⟩ := d.mass_bounds h
  have hpay := Fields.lower_image_shares d.I d.f d.p d.a d.u d.Z d.E
    (d.ambient h) h.speed h.tilt h.multiplier (fun α _ => (d.u_pos h α).le)
    h.lapse hd hτ hη hr (d.R_one h) hV d.H_nonneg hHV (d.input_bound h) hsmall
  exact (d.native_split_bound h).trans (add_le_add hpay (d.spacing_sum_bound h))

/-- Use the one multiplier chosen for all rows. The integrable error
contains no unweighted lower mass or inverse amplitude. -/
theorem native_eighth (h : d.Regular) {G L H c Λ B C ν₀ Δ : ℝ}
    (hr : c * d.g d.x * d.ε ≤ d.r)
    (hν : d.ν = ν₀ / d.ε) (hcut : LowerMatrix.Profile d.cut (Δ*d.ε^2))
    (hx : |d.p (some 0)| ≤ Δ*d.ε^2) (hC : d.squaredCost ≤ C)
    (hplan : LowerMatrix.Plan G L H c
      (LowerMatrix.jointThreshold Λ d.A₀ B C d.R) ν₀ Δ) :
    d.total ≤ (1/8*d.g d.x*d.f.m' d.p)*d.Q₀ + (1/8*d.r)*d.V +
      (1/8*c*d.g d.x*d.ε)*d.S^2 + d.m ^ (-(4/5:ℝ))*d.errorCost*d.S^2 := by
  obtain ⟨hd,hsmall⟩ := hplan.row_eighth d.f d.p h.amp hν hcut hx h.metric
    (zero_le_one.trans (d.R_one h))
  exact d.native_paid h (by norm_num : (0:ℝ) < 1/8) (by norm_num : (0:ℝ) ≤ 1/8)
    hr hd (hsmall _ d.squared_nonneg hC)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData

#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.input_bound
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.native_paid
#print axioms MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData.native_eighth
