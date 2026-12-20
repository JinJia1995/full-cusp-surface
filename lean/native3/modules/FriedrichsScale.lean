import SobolevMollifier
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.FDeriv.Mul

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ContDiff
noncomputable section

def scaleBump (n : ℕ) (a : ℝ) (ha : 0 < a) : ContDiffBump (0 : Point n) :=
  ⟨a/2, a, half_pos ha, half_lt_self ha⟩

theorem scaleBump_eq (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Point n) :
    scaleBump n a ha x = scaleBump n 1 one_pos (a⁻¹ • x) := by
  simp only [ContDiffBump.apply, scaleBump, sub_zero, smul_smul]
  have h : a / (a / 2) = 1 / (1 / 2 : ℝ) := by field_simp [ha.ne']
  have h' : (a / 2)⁻¹ = (1 / 2 : ℝ)⁻¹ * a⁻¹ := by field_simp [ha.ne']
  rw [h, h']

def scaleKernel (n : ℕ) (a : ℝ) (ha : 0 < a) : Point n → ℝ :=
  (scaleBump n a ha).normed volume

theorem scaleKernel_eq (n : ℕ) (a : ℝ) (ha : 0 < a) (x : Point n) :
    scaleKernel n a ha x =
      (a ^ Module.finrank ℝ (Point n))⁻¹ * scaleKernel n 1 one_pos (a⁻¹ • x) := by
  have hmass : (∫ y : Point n, scaleBump n a ha y) =
      (a ^ Module.finrank ℝ (Point n)) * (∫ y : Point n, scaleBump n 1 one_pos y) := by
    simp_rw [scaleBump_eq n a ha]
    simpa only [smul_eq_mul] using
      Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point n))
        (scaleBump n 1 one_pos : Point n → ℝ) ha.le
  simp only [scaleKernel, ContDiffBump.normed_def]
  rw [hmass, scaleBump_eq n a ha x]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem repoKernel_scale (n : ℕ) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    Cusp.Cartesian.kernel (n := n) hr i =
      scaleKernel n _ (Cusp.Cartesian.smoothingBump n hr i).rOut_pos := rfl

theorem scaleKernel_fderiv (n : ℕ) (a : ℝ) (ha : 0 < a) (x v : Point n) :
    fderiv ℝ (scaleKernel n a ha) x v =
      ((a ^ Module.finrank ℝ (Point n))⁻¹ * a⁻¹) *
        fderiv ℝ (scaleKernel n 1 one_pos) (a⁻¹ • x) v := by
  let D := (a⁻¹ : ℝ) • ContinuousLinearMap.id ℝ (Point n)
  have hd : HasFDerivAt (fun x : Point n => a⁻¹ • x) D x := D.hasFDerivAt
  have hs : ContDiff ℝ 1 (scaleKernel n 1 one_pos) := (scaleBump n 1 one_pos).contDiff_normed
  have hb := ((hs.differentiable le_rfl _).hasFDerivAt.comp x hd).const_smul
    ((a ^ Module.finrank ℝ (Point n))⁻¹)
  have he : (fun x : Point n => (a ^ Module.finrank ℝ (Point n))⁻¹ •
      scaleKernel n 1 one_pos (a⁻¹ • x)) = scaleKernel n a ha :=
    funext fun x => (scaleKernel_eq n a ha x).symm
  simp only [Function.comp_apply] at hb
  rw [he] at hb
  rw [hb.fderiv]
  simp [D, mul_assoc]

theorem scaleKernel_deriv_L1 (n : ℕ) (a : ℝ) (ha : 0 < a) (v : Point n) :
    (∫ x : Point n, ‖fderiv ℝ (scaleKernel n a ha) x v‖) =
      (∫ x : Point n, ‖fderiv ℝ (scaleKernel n 1 one_pos) x v‖) / a := by
  have hp : 0 < a ^ Module.finrank ℝ (Point n) := pow_pos ha _
  simp only [scaleKernel_fderiv n a ha, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hp.le), abs_of_nonneg (inv_nonneg.mpr ha.le)]
  rw [integral_const_mul]
  have hmass := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure (Point n))
    (fun x => |fderiv ℝ (scaleKernel n 1 one_pos) x v|) ha.le
  rw [hmass]
  simp only [smul_eq_mul, div_eq_mul_inv]
  field_simp [ha.ne', hp.ne']
  ring


theorem repoKernel_firstMoment (n : ℕ) {r : ℝ} (hr : 0 < r) (i : ℕ) :
    (∫ z : Point n, ‖z‖ * Cusp.Cartesian.kernel hr i z) ≤
      (Cusp.Cartesian.smoothingBump n hr i).rOut := by
  let b := Cusp.Cartesian.smoothingBump n hr i
  let k := b.normed volume
  change (∫ z : Point n, ‖z‖ * k z) ≤ b.rOut
  have hk : HasCompactSupport k := b.hasCompactSupport_normed
  have hc : Continuous k := b.continuous_normed
  have hks : Integrable k := b.integrable_normed
  have hmi : Integrable (fun z => ‖z‖ * k z) := by
    apply (continuous_norm.mul hc).integrable_of_hasCompactSupport
    apply HasCompactSupport.mono' hk
    intro z hz
    exact subset_closure (show z ∈ Function.support k from fun h0 => hz (by simp [h0]))
  calc
    _ ≤ ∫ z : Point n, b.rOut * k z := by
      apply integral_mono hmi (hks.const_mul _)
      intro z
      by_cases hz : k z = 0
      · simp [hz]
      · exact mul_le_mul_of_nonneg_right (Cusp.Cartesian.kernel_small hr i hz).le
          (b.nonneg_normed _)
    _ = b.rOut := by
      rw [integral_const_mul, b.integral_normed, mul_one]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.scaleKernel_deriv_L1
#print axioms Cusp.LocalConstruction.repoKernel_firstMoment
