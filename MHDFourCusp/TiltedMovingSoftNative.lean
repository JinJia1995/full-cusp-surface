import MHDFourCusp.TiltedRowWork
import MHDFourCusp.TiltedMovingPlain

/-!
# The critical native row at a larger weight base

The physical input is estimated before applying M. Only the unweighted
lower time form enters Young's inequality. The new base need not be
a lower bound on the physical spacing.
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
open Joint.Higher (plainSize plain_state_tame)
open scoped ContDiff

variable (d : NativeData)


def weighted (w : ℝ) : NativeData := {d with m := w}

def plain (w : ℝ) := plainSize d.q d.F d.ε d.N w d.x

variable {w : ℝ}

theorem input_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U) (α : Word) (hα : α ∈ d.I) :
    (d.weighted w).u α * ‖d.E α‖ ≤
      d.mainCost * (Real.sqrt (d.weighted w).H₀ + d.plain w) := by
  obtain ⟨hα₀,hα₁,_⟩ := d.orders hα
  let b := c d.q d.p
  let T := lowerWordCost d.M d.L * (Real.sqrt (d.weighted w).H₀ + d.plain w) / d.ε
  let A := normalizedSource d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α d.ε
  let C := rowSourceCost (d.N-1) d.U d.CF d.CO d.P₀ d.Γ d.K₂ d.B
  have hP := zero_le_one.trans h.physical.one
  have hT : 0 ≤ T := by
    have he := h.amp
    have hS := (show 0 ≤ d.plain w from Real.sqrt_nonneg _)
    unfold T lowerWordCost
    positivity
  have hz : ContDiffAt ℝ ∞ d.zN d.x :=
    (LowerMatrix.normalized_smooth d.ε).contDiffAt.comp d.x h.state_smooth
  have hzT : Tame (d.N-1) w T d.U d.zN d.x :=
    plain_state_tame d.q d.t d.d₀ d.g d.cut d.ν d.x d.N w
      hw.1 h.amp h.amp_le h.units h.test h.center h.low_one h.time h.spacing
      h.valid h.inverse h.state_smooth h.speed h.tilt h.drift h.multiplier hlow
  have hΓ : 0 ≤ d.Γ :=
    (norm_nonneg (jet [] (clockScalar (F := Grad Q →L[ℝ] Rows)
      (fun y => clockWeight (d.g y) (lowerClockSlope d.t d.g y) none)) d.x)).trans
        (h.branches none [] (by simp))
  have hbound : (d.weighted w).u α * ‖A‖ ≤ C*(d.ε*T) :=
    row_source_bound d.e d.zN d.g (lowerClockSlope d.t d.g) d.x α (d.N-1)
      hw.1 hw.2 hT h.amp.le h.amp_le (zero_le_one.trans h.low_one)
      ((norm_nonneg (clockMaskCLM none)).trans (h.mask none)) hΓ
      ((norm_nonneg (fderiv ℝ (tiltedCoeff d.e) (d.θ d.x))).trans h.op_deriv)
      ((norm_nonneg (step none d.θ d.x)).trans (h.parameter_deriv none))
      hα₀ hα₁ h.clock_smooth h.lapse.ne' h.slope_smooth hz h.normalized.self_of_nhds
      h.center h.composition hzT h.mask h.branches h.op_deriv (fun i _ => h.parameter_deriv i)
  have heq : d.E α = lowerSpatialPre b A :=
    physical_source_units b d.q d.e d.t d.d₀ d.g d.x α d.ε h.amp h.units h.smooth
      h.state_smooth h.clock_smooth h.lapse.ne' h.slope_smooth h.normalized
  have hpre := row_pre_norm b d.P hP h.physical.C
  have hε : d.ε*T = lowerWordCost d.M d.L * (Real.sqrt (d.weighted w).H₀ + d.plain w) := by
    unfold T
    exact mul_div_cancel₀ _ h.amp.ne'
  calc
    _ ≤ (d.weighted w).u α * ((1+2*d.P) * ‖A‖) := by
      rw [heq]
      exact mul_le_mul_of_nonneg_left (((lowerSpatialPre b).le_opNorm A).trans
        (mul_le_mul_of_nonneg_right hpre (norm_nonneg _))) (Real.rpow_nonneg hw.1.le _)
    _ = (1+2*d.P) * ((d.weighted w).u α * ‖A‖) := by ring
    _ ≤ (1+2*d.P) * (C*(d.ε*T)) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by rw [hε]; unfold C mainCost; ring

theorem split_at (h : d.Regular) (w : ℝ) :
    (d.weighted w).total ≤ d.f.lowerImageWork d.p d.a d.I (d.weighted w).u d.Z (fun α => d.g d.x • d.E α) +
      ∑ α ∈ d.I, ((d.weighted w).u α)^2 * |d.spacing α| := by
  let main := fun α => lowerWork d.G (d.W α) d.p d.a
    (d.f.M d.p (d.g d.x • d.E α))
  have hm : d.f.lowerImageWork d.p d.a d.I (d.weighted w).u d.Z (fun α => d.g d.x • d.E α) =
      ∑ α ∈ d.I, ((d.weighted w).u α)^2 * |main α| := by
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
  change ((d.weighted w).u α)^2 * |nativeRow d.G (d.W α) d.p d.a (d.g d.x)| ≤ _
  rw [he,← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg _)


theorem critical_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U)
    {τ η c : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η)
    (hr : c * d.g d.x * d.ε ≤ d.r) (hd : 0 < d.f.m' d.p)
    (hsmall : 6 * ‖d.f.A d.p‖ * d.squaredCost * d.R ≤ τ*η*c*d.ε*d.f.m' d.p) :
    let e := d.weighted w
    e.total ≤ (τ*d.g d.x*d.f.m' d.p)*e.Q₀ + (η*d.r)*e.V +
      (η*c*d.g d.x*d.ε)*(d.plain w)^2 + ∑ α ∈ e.I, (e.u α)^2 * |d.spacing α| := by
  intro e
  have hV := entrance_mass_sum d.q d.t d.d₀ d.g d.cut d.ν d.x d.N w
    h.amp h.units h.test h.center (h.lower.le.trans h.min) h.spacing
    (d.ambient h) h.multiplier h.speed h.drift h.tilt
  have hpay := Fields.lower_image_shares d.I d.f d.p d.a e.u d.Z d.E
    (d.ambient h) h.speed h.tilt h.multiplier (fun α _ => Real.rpow_nonneg hw.1.le _)
    h.lapse hd hτ hη hr (d.R_one h) hV.1 e.H_nonneg hV.2.1
    (d.input_at h hw hlow) hsmall
  exact (d.split_at h w).trans (add_le_add hpay le_rfl)

theorem critical_eighth_at (h : d.Regular) (hw : w ∈ Set.Ioc 0 1)
    (hlow : ∀ β : Word, β.length ≤ d.N → 2*β.length ≤ d.N+1 →
      w ^ low β * ‖jet β d.zN d.x‖ ≤ d.U)
    {G L H c Λ B C ν₀ Δ : ℝ}
    (hr : c * d.g d.x * d.ε ≤ d.r)
    (hν : d.ν = ν₀ / d.ε) (hcut : LowerMatrix.Profile d.cut (Δ*d.ε^2))
    (hx : |d.p (some 0)| ≤ Δ*d.ε^2) (hC : d.squaredCost ≤ C)
    (hplan : LowerMatrix.Plan G L H c
      (LowerMatrix.jointThreshold Λ d.A₀ B C d.R) ν₀ Δ) :
    let e := d.weighted w
    e.total ≤ (1/8*d.g d.x*d.f.m' d.p)*e.Q₀ + (1/8*d.r)*e.V +
      (1/8*c*d.g d.x*d.ε)*(d.plain w)^2 + ∑ α ∈ e.I, (e.u α)^2 * |d.spacing α| := by
  obtain ⟨hd,hsmall⟩ := hplan.row_eighth d.f d.p h.amp hν hcut hx h.metric
    (zero_le_one.trans (d.R_one h))
  exact d.critical_at h hw hlow (by norm_num : (0:ℝ) < 1/8)
    (by norm_num : (0:ℝ) ≤ 1/8) hr hd (hsmall _ d.squared_nonneg hC)

#print axioms input_at
#print axioms critical_eighth_at
end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial.NativeData
end
