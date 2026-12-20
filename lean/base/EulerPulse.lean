import EulerSymbols
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A speed profile with a single point of strongest compression

We prescribe the negative derivative of the speed. The cutoff makes
the speed constant on each tail. The factor 1/(1+x²) makes the maximum
of the bump strict and determines its second derivative at the origin.
-/
namespace Cusp.Euler
open Filter
open scoped ContDiff Topology
noncomputable section

def cutoff : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

def bump (x : ℝ) : ℝ := cutoff x / (1 + x^2)

def pulse (v₀ A x : ℝ) : ℝ := v₀ - A * ∫ y in (0 : ℝ)..x, bump y

theorem bump_smooth : ContDiff ℝ ∞ bump :=
  cutoff.contDiff.div (contDiff_const.add (contDiff_id.pow 2))
    (fun x => (add_pos_of_pos_of_nonneg zero_lt_one (sq_nonneg x)).ne')

theorem bump_near : bump =ᶠ[𝓝 0] fun x => 1 / (1 + x^2) := by
  filter_upwards [cutoff.eventuallyEq_one] with x hx
  exact congrArg (fun y : ℝ => y / (1 + x^2)) hx

theorem bump_peak : bump 0 = 1 := by
  simpa using bump_near.eq_of_nhds

theorem bump_strict (x : ℝ) (hx : x ≠ 0) : bump x < 1 := by
  have h := sq_pos_of_ne_zero hx
  apply (div_lt_iff₀ (add_pos zero_lt_one h)).mpr
  rw [one_mul]
  exact cutoff.le_one.trans_lt (lt_add_of_pos_right _ h)

theorem bump_vanish (x : ℝ) (hx : 2 ≤ |x|) : bump x = 0 := by
  have h : cutoff.rOut ≤ dist x (0 : ℝ) := by
    rw [dist_zero_right, Real.norm_eq_abs]
    exact hx
  rw [bump, cutoff.zero_of_le_dist h, zero_div]

theorem pulse_hasDerivAt (v₀ A x : ℝ) : HasDerivAt (pulse v₀ A) (-A * bump x) x := by
  have h := bump_smooth.continuous
  have hi := intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable 0 x)
    (h.stronglyMeasurableAtFilter _ _) h.continuousAt
  rw [neg_mul]
  exact (hi.const_mul A).const_sub v₀

theorem pulse_deriv (v₀ A : ℝ) : deriv (pulse v₀ A) = fun x => -A * bump x :=
  funext fun x => (pulse_hasDerivAt v₀ A x).deriv

theorem pulse_smooth (v₀ A : ℝ) : ContDiff ℝ ∞ (pulse v₀ A) := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (pulse_hasDerivAt v₀ A x).differentiableAt, ?_⟩
  rw [pulse_deriv]
  exact contDiff_const.mul bump_smooth

end
end Cusp.Euler
