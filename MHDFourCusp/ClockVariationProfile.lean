import Strip
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp

/-!
# Variation of the squared cutoff on a shrinking periodic cell

It is the integral of the absolute slope, not its supremum, that
enters both normal faces. The constant below is independent of the
longitudinal aperture and of the position of the transverse periods.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.Terminal.ClockVariation
open Cusp Set MeasureTheory

variable {δ : ℝ}
def cutoff (δ l : ℝ) :=
  Real.smoothTransition ((δ - l)/(δ/2)) * Real.smoothTransition ((δ + l)/(δ/2))

theorem cutoff_one (hd : 0 < δ) {l : ℝ} (hl : |l| ≤ δ/2) : cutoff δ l = 1 := by
  have hh := abs_le.mp hl
  rw [cutoff,Real.smoothTransition.one_of_one_le ((le_div_iff₀ (half_pos hd)).mpr
    (by linarith only [hh.2])),Real.smoothTransition.one_of_one_le
      ((le_div_iff₀ (half_pos hd)).mpr (by linarith only [hh.1])),one_mul]

theorem cutoff_smooth (r : ℝ) : ContDiff ℝ 1 (cutoff r) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (r/2))).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const (r/2)))

theorem cutoff_rescale {r : ℝ} (hr : 0 < r) :
    cutoff r = fun x => cutoff 1 (x/r) := by
  funext x
  unfold cutoff
  congr 2 <;> field_simp

theorem cutoff_rate {r : ℝ} (hr : 0 < r) (x : ℝ) :
    deriv (cutoff r) x = deriv (cutoff 1) (x/r) / r := by
  have h := ((cutoff_smooth 1).differentiable le_rfl (x/r)).hasDerivAt
  rw [cutoff_rescale hr]
  simpa only [Function.comp_def, mul_one_div] using
    (h.comp x ((hasDerivAt_id' x).div_const r)).deriv

theorem variation_on_parent (A B : Strip.Point 2) :
    ∃ Z ≥ (0:ℝ), ∀ {a b : Strip.Point 2} {r : ℝ},
      a ≤ b → Icc a b ⊆ Icc A B → 0 < r → (∀ z ∈ Icc a b, |z 0| ≤ 2*r) →
      (∫ z in Icc a b, |2 * cutoff r (z 0) * deriv (cutoff r) (z 0)|) ≤ Z := by
  let f := fun x : ℝ => 2 * cutoff 1 x * deriv (cutoff 1) x
  have cf : Continuous f := (continuous_const.mul (cutoff_smooth 1).continuous).mul
    ((cutoff_smooth 1).continuous_deriv le_rfl)
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    cf.continuousOn
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by norm_num))
  let P := |B 1 - A 1| * |B 2 - A 2|
  have hp : 0 ≤ P := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨4*C*P,by positivity,?_⟩
  intro a b r hab hsub hr hz
  have hbound (z : Strip.Point 2) (hu : z ∈ Icc a b) :
      ‖|2 * cutoff r (z 0) * deriv (cutoff r) (z 0)|‖ ≤ C/r := by
    have h : z 0/r ∈ Icc (-2:ℝ) 2 := by
      rw [mem_Icc,← abs_le,abs_div,abs_of_pos hr]
      exact (div_le_iff₀ hr).mpr (hz z hu)
    rw [Real.norm_eq_abs,abs_abs,cutoff_rate hr,← mul_div_assoc,abs_div,abs_of_pos hr]
    rw [cutoff_rescale hr]
    exact div_le_div_of_nonneg_right (by simpa only [Real.norm_eq_abs,f] using hC _ h) hr.le
  have hwidth : b 0 - a 0 ≤ 4*r := by
    have h₀ := (abs_le.mp (hz a (left_mem_Icc.mpr hab))).1
    have h₁ := (abs_le.mp (hz b (right_mem_Icc.mpr hab))).2
    linarith only [h₀,h₁]
  obtain ⟨ha,hb⟩ := (Icc_subset_Icc_iff hab).mp hsub
  have hside (i) : b i - a i ≤ |B i - A i| :=
    (sub_le_sub (hb i) (ha i)).trans (le_abs_self _)
  have hv : volume.real (Icc a b) ≤ (4*r)*P := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal hab,Fin.prod_univ_three, mul_assoc]
    exact mul_le_mul hwidth
      (mul_le_mul (hside 1) (hside 2) (sub_nonneg.mpr (hab 2)) (abs_nonneg _))
      (mul_nonneg (sub_nonneg.mpr (hab 1)) (sub_nonneg.mpr (hab 2))) (by positivity)
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top hbound).trans ?_
  exact (mul_le_mul_of_nonneg_left hv (div_nonneg hc hr.le)).trans_eq (by field_simp; ring)

end MHDFourCusp.Terminal.ClockVariation
end
