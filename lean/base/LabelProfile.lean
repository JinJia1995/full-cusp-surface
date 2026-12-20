import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
# A bounded primitive for the normal multiplier

Only one derivative of the multiplier occurs in the flux identity.
Integrating a continuous cutoff gives a C¹ profile. Its derivative
is one in the central interval and vanishes outside twice that interval.
-/
namespace Cusp.StripNorm
open Set MeasureTheory
noncomputable section

/-- The size of the primitive is controlled by the length of the part
of the integration interval on which the cutoff may be nonzero. -/
theorem profile_primitive_bound {f : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (hc : Continuous f) (hb : ∀ x, |f x| ≤ 1) (hz : ∀ x, r ≤ |x| → f x = 0)
    (x : ℝ) : |∫ s in (0:ℝ)..x, f s| ≤ r := by
  have inside (y : ℝ) (hy : |y| ≤ r) : |∫ s in (0:ℝ)..y, f s| ≤ r := by
    have hu := intervalIntegral.norm_integral_le_of_norm_le_const (f := f)
      (a := 0) (b := y) (C := 1) (fun t _ => by rw [Real.norm_eq_abs]; exact hb t)
    rw [Real.norm_eq_abs, one_mul, sub_zero] at hu
    exact hu.trans hy
  have outside (y : ℝ) (hy : |y| ≤ r) (hxy : ∀ t ∈ uIcc y x, r ≤ |t|) :
      |∫ s in (0:ℝ)..x, f s| ≤ r := by
    have he : (∫ s in y..x, f s) = ∫ _ in y..x, (0:ℝ) :=
      intervalIntegral.integral_congr (fun t ht => hz t (hxy t ht))
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 y)
      (hc.intervalIntegrable y x), he, intervalIntegral.integral_zero, add_zero]
    exact inside y hy
  rcases le_total x (-r) with hlo | hlo
  · apply outside (-r) (by rw [abs_neg, abs_of_nonneg hr])
    rw [uIcc_of_ge hlo]
    exact fun t ht => (le_neg.mp ht.2).trans (neg_le_abs t)
  rcases le_total x r with hhi | hhi
  · exact inside x (abs_le.mpr ⟨hlo,hhi⟩)
  apply outside r (abs_of_nonneg hr).le
  rw [uIcc_of_le hhi]
  exact fun t ht => ht.1.trans (le_abs_self t)

/-- Integrate a trapezoidal cutoff on the label line. The unit slope
over the central interval is independent of its half-width. -/
theorem label_profile {δ : ℝ} (hd : 0 < δ) :
    ∃ ω : ℝ → ℝ, ContDiff ℝ 1 ω ∧ (∀ x, |ω x| ≤ 2 * δ) ∧
      (∀ x, 0 ≤ deriv ω x) ∧ (∀ x, deriv ω x ≤ 1) ∧
      (∀ x, |x| ≤ δ → deriv ω x = 1) := by
  let f := fun x : ℝ => max 0 (min 1 ((2 * δ - |x|) / δ))
  have hc : Continuous f :=
    continuous_const.max (continuous_const.min ((continuous_const.sub continuous_id.abs).div_const δ))
  have hl (x : ℝ) : 0 ≤ f x := le_max_left _ _
  have hu (x : ℝ) : f x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have hz (x : ℝ) (hx : 2 * δ ≤ |x|) : f x = 0 :=
    max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hd.le))
  let ω := fun x => ∫ s in (0:ℝ)..x, f s
  have hw (x : ℝ) : HasDerivAt ω (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have he : deriv ω = f := funext fun x => (hw x).deriv
  refine ⟨ω,contDiff_one_iff_deriv.mpr ⟨fun x => (hw x).differentiableAt, he.symm ▸ hc⟩,
    profile_primitive_bound (mul_nonneg zero_le_two hd.le) hc
      (fun x => (abs_of_nonneg (hl x)).trans_le (hu x)) hz, ?_⟩
  rw [he]
  refine ⟨hl,hu,?_⟩
  intro x hx
  have h : 1 ≤ (2 * δ - |x|) / δ := (le_div_iff₀ hd).mpr (by linarith only [hx])
  unfold f
  rw [min_eq_left h, max_eq_right zero_le_one]

end
end Cusp.StripNorm
