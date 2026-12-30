import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The single initial bump and its two compression labels

The pressure perturbation is proportional to `ψ`. The two right-going modes
see the negative minimum of its derivative at `q`. The two left-going modes
see the positive maximum at `-q`.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section
namespace MHDFourCusp.Bump

def ψ (x : ℝ) := expNegInvGlue (1 - x ^ 2)

/-- The fourth root of 1/3. -/
def q : ℝ := Real.sqrt (Real.sqrt (1 / 3))

def m : ℝ := -deriv ψ q

theorem q_pos : 0 < q := by unfold q; positivity

theorem q_fourth : q ^ 4 = 1 / 3 := by
  unfold q
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by norm_num)]

theorem q_lt_one : q < 1 := by
  by_contra! h
  have hx := one_le_pow₀ h (n := 4)
  linarith [q_fourth]

theorem smooth : ContDiff ℝ ∞ ψ :=
  expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

theorem inside {x : ℝ} (h : |x| < 1) :
    ψ x = Real.exp (-1 / (1 - x ^ 2)) := by
  have ht : 0 < 1 - x ^ 2 := by nlinarith [sq_abs x, abs_nonneg x]
  unfold ψ expNegInvGlue
  rw [if_neg ht.not_le]
  simp [div_eq_mul_inv]

theorem outside {x : ℝ} (h : 1 ≤ |x|) : ψ x = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x])

theorem compact : HasCompactSupport ψ := by
  apply HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (K := Set.Icc (-1 : ℝ) 1)
  intro x hx
  rw [mem_Icc, ← abs_le]
  exact le_of_not_gt fun h => hx (outside h.le)

theorem even (x : ℝ) : ψ (-x) = ψ x := by simp [ψ]

private theorem glue (y : ℝ) : HasDerivAt expNegInvGlue ((y⁻¹) ^ 2 * expNegInvGlue y) y := by
  simpa using expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul 1 y

theorem slope (x : ℝ) :
    HasDerivAt ψ ((-2 * x) / (1 - x ^ 2) ^ 2 * ψ x) x := by
  have h := (glue (1 - x ^ 2)).comp x (((hasDerivAt_id' x).pow 2).const_sub 1)
  convert h using 1
  simp [ψ, div_eq_mul_inv]
  ring

theorem slope_eq (x : ℝ) : deriv ψ x = (-2 * x) / (1 - x ^ 2) ^ 2 * ψ x :=
  (slope x).deriv

theorem odd (x : ℝ) : deriv ψ (-x) = -deriv ψ x := by
  rw [slope_eq, slope_eq, even, neg_sq]
  ring

private theorem room {x : ℝ} (h : |x| < 1) : 0 < 1 - x ^ 2 := by
  nlinarith [sq_abs x, abs_nonneg x]

theorem positive {x : ℝ} (h : |x| < 1) : 0 < ψ x :=
  expNegInvGlue.pos_of_pos (room h)

/-- The two zeros of the numerator in the interior are the two candidate labels. -/
theorem curvature {x : ℝ} (h : |x| < 1) :
    HasDerivAt (deriv ψ) ((6 * x ^ 4 - 2) / (1 - x ^ 2) ^ 4 * ψ x) x := by
  have denom := room h
  have hnum := (hasDerivAt_id' x).const_mul (-2)
  have hden := (((hasDerivAt_id' x).pow 2).const_sub 1).pow 2
  have hm := (hnum.div hden (pow_ne_zero 2 denom.ne')).mul (slope x)
  rw [show deriv ψ = fun t => (-2 * t) / (1 - t ^ 2) ^ 2 * ψ t from funext slope_eq]
  convert hm using 1
  norm_num
  field_simp
  ring

private theorem third {x : ℝ} (h : |x| < 1) (he : x ^ 4 = 1 / 3) :
    deriv (deriv (deriv ψ)) x = 24 * x ^ 3 / (1 - x ^ 2) ^ 4 * ψ x := by
  have hnum := (((hasDerivAt_id' x).pow 4).const_mul 6).sub_const 2
  have hden := (((hasDerivAt_id' x).pow 2).const_sub 1).pow 4
  have hm := (hnum.div hden (pow_ne_zero 4 (room h).ne')).mul (slope x)
  have heq : deriv (deriv ψ) =ᶠ[𝓝 x]
      fun t => (6 * t ^ 4 - 2) / (1 - t ^ 2) ^ 4 * ψ t := by
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds h)] with t ht
    exact (curvature ht).deriv
  rw [(hm.congr_of_eventuallyEq heq).deriv]
  have hz : 6 * x ^ 4 - 2 = 0 := by linarith
  have hd := room h
  simp only [hz, zero_mul, zero_div, sub_zero, add_zero, Nat.cast_ofNat, mul_one]
  field_simp
  ring

private theorem q_in : |q| < 1 := by
  rw [abs_of_pos q_pos]
  exact q_lt_one

theorem third_q_pos : 0 < deriv (deriv (deriv ψ)) q := by
  rw [third q_in q_fourth]
  have := positive q_in
  have := room q_in
  have := q_pos
  positivity

theorem third_neg_q_neg : deriv (deriv (deriv ψ)) (-q) < 0 := by
  have h := third_q_pos
  rw [third q_in q_fourth] at h
  rw [third (by simpa only [abs_neg] using q_in) (by rw [show (-q) ^ 4 = q ^ 4 by ring, q_fourth]), even, neg_sq]
  convert neg_neg_of_pos h using 1
  ring

theorem m_pos : 0 < m := by
  unfold m
  rw [slope_eq, ← neg_mul, ← neg_div, ← neg_mul, neg_neg]
  have := positive q_in
  have := room q_in
  have := q_pos
  positivity

theorem deriv_q : deriv ψ q = -m := by simp [m]

theorem deriv_neg_q : deriv ψ (-q) = m := odd q

private theorem left : StrictAntiOn (deriv ψ) (Icc 0 q) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (smooth.continuous_deriv (by simp)).continuousOn
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  have hi : |x| < 1 := by rw [abs_of_pos hx.1]; exact hx.2.trans q_lt_one
  rw [(curvature hi).deriv]
  have hn : 6 * x ^ 4 - 2 < 0 := by
    linarith [pow_lt_pow_left₀ hx.2 hx.1.le (show 4 ≠ 0 by decide), q_fourth]
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos hn (pow_pos (room hi) 4)) (positive hi)

private theorem right : StrictMonoOn (deriv ψ) (Icc q 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (smooth.continuous_deriv (by simp)).continuousOn
  intro x hx
  rw [interior_Icc, mem_Ioo] at hx
  have hi : |x| < 1 := by rw [abs_of_pos (q_pos.trans hx.1)]; exact hx.2
  rw [(curvature hi).deriv]
  have hn : 0 < 6 * x ^ 4 - 2 := by
    linarith [pow_lt_pow_left₀ hx.1 q_pos.le (show 4 ≠ 0 by decide), q_fourth]
  exact mul_pos (div_pos hn (pow_pos (room hi) 4)) (positive hi)

/-- Strict global minimum, including the points where the bump is flat. -/
theorem deriv_min {x : ℝ} (hx : x ≠ q) : -m < deriv ψ x := by
  by_cases h : x ≤ 0
  · rw [slope_eq]
    exact lt_of_lt_of_le (neg_neg_of_pos m_pos)
      (mul_nonneg (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (by norm_num) h) (sq_nonneg _))
        (expNegInvGlue.nonneg _))
  by_cases h' : 1 ≤ x
  · rw [slope_eq, outside (h'.trans (le_abs_self x)), mul_zero]
    exact neg_neg_of_pos m_pos
  rw [← deriv_q]
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · exact left ⟨(not_le.mp h).le, hlt.le⟩ ⟨q_pos.le, le_rfl⟩ hlt
  · exact right ⟨le_rfl, q_lt_one.le⟩ ⟨hgt.le, (not_le.mp h').le⟩ hgt

/-- The opposite family has the reflected compression label. -/
theorem deriv_max {x : ℝ} (hx : x ≠ -q) : deriv ψ x < m := by
  have ht := deriv_min (x := -x) (by exact fun he => hx (neg_eq_iff_eq_neg.mp he))
  rwa [odd, neg_lt_neg_iff] at ht

theorem second_q : deriv (deriv ψ) q = 0 := by
  rw [(curvature q_in).deriv, show 6 * q ^ 4 - 2 = 0 by linarith [q_fourth],
    zero_div, zero_mul]

theorem second_neg_q : deriv (deriv ψ) (-q) = 0 := by
  rw [(curvature (by simpa only [abs_neg] using q_in)).deriv,
    show (-q) ^ 4 = q ^ 4 by ring, show 6 * q ^ 4 - 2 = 0 by linarith [q_fourth],
    zero_div, zero_mul]

/-- The initial compression test for any positive factor and either direction. -/
theorem compression {A σ : ℝ} (hA : 0 < A) (hσ : σ = 1 ∨ σ = -1) :
    let P : ℝ → ℝ := fun x => σ * A * deriv ψ x
    let a := σ * q
    P a = -(m * A) ∧ (∀ x, x ≠ a → P a < P x) ∧
      deriv P a = 0 ∧ 0 < deriv (deriv P) a := by
  have d₁ := (contDiff_infty_iff_deriv.mp
    (contDiff_infty_iff_deriv.mp smooth).2)
  have d₂ := (contDiff_infty_iff_deriv.mp d₁.2).1
  have dP : deriv (fun x => σ * A * deriv ψ x) =
      fun x => σ * A * deriv (deriv ψ) x := by
    funext x
    exact ((d₁.1 x).hasDerivAt.const_mul _).deriv
  have ddP : deriv (fun x => σ * A * deriv (deriv ψ) x) =
      fun x => σ * A * deriv (deriv (deriv ψ)) x := by
    funext x
    exact ((d₂ x).hasDerivAt.const_mul _).deriv
  dsimp only
  rw [dP, ddP]
  rcases hσ with rfl | rfl
  · simp only [one_mul, deriv_q, second_q, mul_zero, true_and]
    exact ⟨by ring, fun _ hx => mul_lt_mul_of_pos_left (deriv_min hx) hA,
      mul_pos hA third_q_pos⟩
  · simp only [neg_one_mul, deriv_neg_q, second_neg_q, mul_zero, true_and]
    exact ⟨by ring, fun _ hx => mul_lt_mul_of_neg_left (deriv_max hx) (neg_neg_of_pos hA),
      mul_pos_of_neg_of_neg (neg_neg_of_pos hA) third_neg_q_neg⟩

end MHDFourCusp.Bump
