import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Inverting a signed cubic with a quantified remainder

This estimate is pointwise in the label. Its hypotheses are the Taylor estimates
in a single longitudinal fiber, not any differentiability of the inverse.
-/

namespace Cusp.TerminalUpgrade

noncomputable def signedCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then |x| ^ (1 / 3 : ℝ) else -(|x| ^ (1 / 3 : ℝ))

theorem abs_signedCbrt (x : ℝ) :
    |signedCbrt x| = |x| ^ (1 / 3 : ℝ) := by
  unfold signedCbrt
  split <;> simp [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _)]

theorem signedCbrt_cube (x : ℝ) : signedCbrt x ^ 3 = x := by
  have hc : (|x| ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = |x| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
    norm_num
  unfold signedCbrt
  split <;> rename_i hx
  · rw [hc, abs_of_nonneg hx]
  · rw [show (- (|x| ^ (1 / 3 : ℝ))) ^ (3 : ℕ) = -((|x| ^ (1 / 3 : ℝ)) ^ (3 : ℕ))
      by ring, hc, abs_of_neg (lt_of_not_ge hx), neg_neg]

theorem signedCbrt_mul (x y : ℝ) : signedCbrt (x * y) = signedCbrt x * signedCbrt y := by
  apply (show Odd (3 : ℕ) by decide).pow_injective
  change signedCbrt (x * y) ^ (3 : ℕ) = (signedCbrt x * signedCbrt y) ^ (3 : ℕ)
  rw [signedCbrt_cube, mul_pow, signedCbrt_cube, signedCbrt_cube]

theorem abs_signedCbrt_sq (x : ℝ) :
    |signedCbrt x| ^ (2 : ℕ) = |x| ^ (2 / 3 : ℝ) := by
  rw [abs_signedCbrt, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  norm_num

theorem cubic_inverse_error {a x k C : ℝ} (hk : 0 < k)
    (h : |x - k * a ^ 3| ≤ C * |a| ^ 4) :
    |a - signedCbrt (x / k)| ≤ (2 * C / k) * |a| ^ 2 := by
  let b := signedCbrt (x / k)
  change |a - b| ≤ (2 * C / k) * |a| ^ 2
  have hb : k * b ^ 3 = x := by
    dsimp [b]
    rw [signedCbrt_cube]
    field_simp
  by_cases ha : a = 0
  · have hx : x = 0 := by
      simpa [ha, abs_eq_zero] using h
    have hb0 : b = 0 := by
      simp [b, hx, signedCbrt, Real.zero_rpow (by norm_num : (1 / 3 : ℝ) ≠ 0)]
    simp [ha, hb0]
  have hpos : 0 < k * |a| ^ 2 / 2 := by positivity
  have hq : |a| ^ 2 / 2 ≤ a ^ 2 + a * b + b ^ 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg (a + b), sq_nonneg b]
  have hf : 0 ≤ a ^ 2 + a * b + b ^ 2 :=
    le_trans (by positivity : 0 ≤ |a| ^ 2 / 2) hq
  have hfac : |x - k * a ^ 3| = k * |a - b| * (a ^ 2 + a * b + b ^ 2) := by
    rw [← hb, show k * b ^ 3 - k * a ^ 3 =
      -(k * (a - b) * (a ^ 2 + a * b + b ^ 2)) by ring, abs_neg,
      abs_mul, abs_mul, abs_of_pos hk, abs_of_nonneg hf]
  have hbound : |a - b| * (k * |a| ^ 2 / 2) ≤ C * |a| ^ 4 := by
    calc
      |a - b| * (k * |a| ^ 2 / 2) = k * |a - b| * (|a| ^ 2 / 2) := by ring
      _ ≤ k * |a - b| * (a ^ 2 + a * b + b ^ 2) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      _ = |x - k * a ^ 3| := hfac.symm
      _ ≤ _ := h
  apply (mul_le_mul_right hpos).mp
  calc
    |a - b| * (k * |a| ^ 2 / 2) ≤ C * |a| ^ 4 := hbound
    _ = ((2 * C / k) * |a| ^ 2) * (k * |a| ^ 2 / 2) := by
      have hfour : |a| ^ (4 : ℕ) = a ^ (4 : ℕ) := by
        rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq_abs, ← pow_mul]
      simp only [hfour, sq_abs]
      field_simp
      ring

theorem cubic_label_size {a x k C : ℝ} (hk : 0 < k)
    (h : |x - k * a ^ 3| ≤ C * |a| ^ 4) (hsmall : C * |a| ≤ k / 2) :
    |a| ^ 2 ≤ (4 / k ^ (2 / 3 : ℝ)) * |x| ^ (2 / 3 : ℝ) := by
  let b := signedCbrt (x / k)
  have hstep : C * |a| ^ 4 ≤ k / 2 * |a| ^ 3 := by
    calc
      C * |a| ^ 4 = (C * |a|) * |a| ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (by positivity)
  have htriangle : k * |a| ^ 3 ≤ |x - k * a ^ 3| + |x| := by
    rw [← abs_pow, ← abs_of_pos hk, ← abs_mul]
    have s := abs_add (-(x - k * a ^ 3)) x
    rw [abs_neg, show -(x - k * a ^ 3) + x = k * a ^ 3 by ring] at s
    simpa only [abs_of_pos hk] using s
  have hhalf : k / 2 * |a| ^ 3 ≤ |x| := by linarith [h.trans hstep]
  have hb : |b| ^ (3 : ℕ) = |x| / k := by
    rw [← abs_pow, show b ^ (3 : ℕ) = x / k from signedCbrt_cube _, abs_div, abs_of_pos hk]
  have ha : |a| ≤ 2 * |b| := by
    by_contra! hlt
    have hp : (2 * |b|) ^ (3 : ℕ) < |a| ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (by positivity) (by decide)
    have hq : |a| ^ (3 : ℕ) ≤ 2 * |b| ^ (3 : ℕ) := by
      rw [hb]
      calc
        |a| ^ (3 : ℕ) ≤ (2 * |x|) / k := (le_div_iff₀ hk).mpr (by linarith)
        _ = 2 * (|x| / k) := by ring
    rw [mul_pow] at hp
    nlinarith [pow_nonneg (abs_nonneg b) 3]
  have hs := pow_le_pow_left₀ (abs_nonneg a) ha 2
  calc
    |a| ^ 2 ≤ (2 * |b|) ^ 2 := hs
    _ = 4 * (|b| ^ 2) := by ring
    _ = (4 / k ^ (2 / 3 : ℝ)) * |x| ^ (2 / 3 : ℝ) := by
      dsimp [b]
      rw [abs_signedCbrt_sq, abs_div, abs_of_pos hk,
        Real.div_rpow (abs_nonneg x) hk.le]
      ring

theorem state_cubic_estimate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v u₀ R : E} {a x k C D : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : |x - k * a ^ 3| ≤ C * |a| ^ 4) (hsmall : C * |a| ≤ k / 2)
    (hu : ‖v - u₀ - a • R‖ ≤ D * |a| ^ 2) :
    ‖v - u₀ - signedCbrt x • (signedCbrt (1 / k) • R)‖ ≤
      ((D + (2 * C / k) * ‖R‖) * (4 / k ^ (2 / 3 : ℝ))) * |x| ^ (2 / 3 : ℝ) := by
  have hb : signedCbrt x * signedCbrt (1 / k) = signedCbrt (x / k) := by
    rw [← signedCbrt_mul, mul_one_div]
  rw [smul_smul, hb]
  let b := signedCbrt (x / k)
  change ‖v - u₀ - b • R‖ ≤ _
  have hid : v - u₀ - b • R = (v - u₀ - a • R) + (a - b) • R := by
    rw [sub_smul]
    abel
  calc
    ‖v - u₀ - b • R‖ ≤ ‖v - u₀ - a • R‖ + ‖(a - b) • R‖ := by
      rw [hid]
      exact norm_add_le _ _
    _ ≤ D * |a| ^ 2 + ((2 * C / k) * |a| ^ 2) * ‖R‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add hu (mul_le_mul_of_nonneg_right (cubic_inverse_error hk hx) (norm_nonneg _))
    _ = (D + (2 * C / k) * ‖R‖) * |a| ^ 2 := by ring
    _ ≤ (D + (2 * C / k) * ‖R‖) * ((4 / k ^ (2 / 3 : ℝ)) * |x| ^ (2 / 3 : ℝ)) :=
      mul_le_mul_of_nonneg_left (cubic_label_size hk hx hsmall) (by positivity)
    _ = _ := by ring

open Filter Asymptotics
open scoped Topology

/-- Transfer the two label-space Taylor estimates through a continuous local
choice of inverse. The state in physical space is specified by the inverse
identity, not by any differentiability assumption on that state. -/
theorem state_cubic_bigO {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Filter ι} {a h : ι → ℝ} {V : ι → E} {a₀ : ℝ}
    {Φ : ℝ → ℝ} {U : ℝ → E} {R : E} {k : ℝ} (hk : 0 < k)
    (ha : Tendsto a L (𝓝 a₀))
    (hx : ∀ᶠ z in L, h z = Φ (a z) - Φ a₀)
    (hu : ∀ᶠ z in L, V z = U (a z))
    (hΦ : (fun s => Φ s - Φ a₀ - k * (s - a₀) ^ 3) =O[𝓝 a₀] (fun s => (s - a₀) ^ 4))
    (hU : (fun s => U s - U a₀ - (s - a₀) • R) =O[𝓝 a₀] (fun s => (s - a₀) ^ 2)) :
    (fun z => V z - U a₀ - signedCbrt (h z) • (signedCbrt (1 / k) • R)) =O[L]
      (fun z => |h z| ^ (2 / 3 : ℝ)) := by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hΦ.comp_tendsto ha)
  obtain ⟨D, hD⟩ := isBigO_iff.mp (hU.comp_tendsto ha)
  let C' := max C 0
  let D' := max D 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hD' : 0 ≤ D' := le_max_right _ _
  have hsmallLim : Tendsto (fun z => C' * |a z - a₀|) L (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => C' * |s - a₀|) :=
      continuous_const.mul (continuous_id.sub continuous_const).abs
    simpa [Function.comp_def] using (hc.continuousAt.tendsto (x := a₀)).comp ha
  have hsmall := hsmallLim.eventually_lt_const (show 0 < k / 2 by positivity)
  refine isBigO_iff.mpr ⟨(D' + (2 * C' / k) * ‖R‖) * (4 / k ^ (2 / 3 : ℝ)), ?_⟩
  filter_upwards [hx, hu, hC, hD, hsmall] with z hz hv hc hd hs
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  simp only [Function.comp_apply, Real.norm_eq_abs, abs_pow] at hc hd
  exact state_cubic_estimate hk hC' hD'
    (hz.symm ▸ hc.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity)))
    hs.le (hv.symm ▸ hd.trans (mul_le_mul_of_nonneg_right (le_max_left D 0) (by positivity)))

#print axioms Cusp.TerminalUpgrade.state_cubic_estimate
#print axioms Cusp.TerminalUpgrade.state_cubic_bigO

end Cusp.TerminalUpgrade
