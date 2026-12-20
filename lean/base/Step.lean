import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A smooth transition on the real line

To differentiate the zero extension of exp (−1/x), we include every power of
1/x in the same family. Differentiation sends each member to a linear
combination of two others. This lets us prove smoothness simultaneously for
the whole family, including at zero.
-/

namespace Cusp.Localize

noncomputable section

open Filter Set
open scoped ContDiff Topology

/-- The auxiliary family, indexed by the power of the reciprocal. -/
def flatPower (k : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then (x⁻¹)^k * Real.exp (-(x⁻¹)) else 0

theorem flatPower_nonpos {x : ℝ} (hx : x ≤ 0) (k : ℕ) :
    flatPower k x = 0 := if_neg (not_lt.mpr hx)

theorem flatPower_positive {x : ℝ} (hx : 0 < x) (k : ℕ) :
    flatPower k x = (x⁻¹)^k * Real.exp (-(x⁻¹)) := if_pos hx

/-- On the right the difference quotient is a power times a decaying
exponential in the variable 1/x. On the left it vanishes. -/
theorem flatPower_origin (k : ℕ) : HasDerivAt (flatPower k) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, ← nhdsLT_sup_nhdsGT, tendsto_sup]
  constructor
  · refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change x < (0 : ℝ) at hx
    simp only [zero_add, flatPower_nonpos hx.le, flatPower_nonpos (le_refl (0 : ℝ)),
      sub_zero, smul_zero]
  · refine ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
      tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp only [Function.comp_apply, zero_add, flatPower_nonpos (le_refl (0 : ℝ)),
      flatPower_positive hx, sub_zero, smul_eq_mul, pow_succ]
    ring

/-- The same recurrence holds on both half-lines and at zero. -/
theorem flatPower_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (flatPower k) (flatPower (k + 2) x - (k : ℝ) * flatPower (k + 1) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [flatPower_nonpos hx.le, flatPower_nonpos hx.le, mul_zero, sub_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact flatPower_nonpos (le_of_lt hy) k
  · simpa only [flatPower_nonpos (le_refl (0 : ℝ)), mul_zero, sub_zero] using
      flatPower_origin k
  · have hi : HasDerivAt (fun y : ℝ => y⁻¹) (-(x⁻¹)^2) x := by
      simpa only [inv_pow] using (hasDerivAt_inv hx.ne')
    have hp : HasDerivAt (fun y : ℝ => (y⁻¹)^k * Real.exp (-(y⁻¹)))
        (flatPower (k + 2) x - (k : ℝ) * flatPower (k + 1) x) x := by
      convert (hi.pow k).mul hi.neg.exp using 1
      rw [flatPower_positive hx, flatPower_positive hx]
      cases k <;> simp only [Nat.cast_zero, Nat.cast_succ, Nat.succ_sub_one, Nat.zero_sub,
        pow_zero, zero_mul, sub_zero, neg_neg] <;> ring
    apply hp.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact flatPower_positive hy k

theorem flatPower_smooth (k : ℕ) : ContDiff ℝ ∞ (flatPower k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.2 fun x => (flatPower_deriv k x).continuousAt
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (flatPower_deriv k x).differentiableAt, by simp, ?_⟩
    have h : deriv (flatPower k) =
        fun x => flatPower (k + 2) x - (k : ℝ) * flatPower (k + 1) x :=
      funext fun x => (flatPower_deriv k x).deriv
    rw [h]
    exact (ih (k + 2)).sub (contDiff_const.mul (ih (k + 1)))

theorem flat_zero_pos {x : ℝ} (hx : 0 < x) : 0 < flatPower 0 x := by
  rw [flatPower_positive hx, pow_zero, one_mul]
  exact Real.exp_pos _

theorem flat_zero_nonneg (x : ℝ) : 0 ≤ flatPower 0 x := by
  rcases le_or_gt x 0 with hx | hx
  · exact (flatPower_nonpos hx 0).ge
  · exact (flat_zero_pos hx).le

/-- Normalize the function by adding its reflection in the denominator.
At each point at least one summand is strictly positive. -/
theorem step_exists :
    ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ u, u ≤ 0 → η u = 0) ∧ (∀ u, 1 ≤ u → η u = 1) := by
  have den (x : ℝ) : 0 < flatPower 0 x + flatPower 0 (1 - x) := by
    rcases le_or_gt x 0 with hx | hx
    · exact add_pos_of_nonneg_of_pos (flat_zero_nonneg _) (flat_zero_pos (by linarith))
    · exact add_pos_of_pos_of_nonneg (flat_zero_pos hx) (flat_zero_nonneg _)
  have h := flatPower_smooth 0
  refine ⟨fun x => flatPower 0 x / (flatPower 0 x + flatPower 0 (1 - x)), ?_, ?_, ?_⟩
  · exact h.div (h.add (h.comp (contDiff_const.sub contDiff_id))) (fun x => (den x).ne')
  · intro u hu
    simp only [flatPower_nonpos hu, zero_div]
  · intro u hu
    have hp : 0 < u := by linarith
    simp only [flatPower_nonpos (sub_nonpos.mpr hu), add_zero, div_self (flat_zero_pos hp).ne']

end

end Cusp.Localize
