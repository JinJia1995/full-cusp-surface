import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace Cusp.LocalConstruction
open Set

/-- A single affine slope bound controls both directions on the same
open interval. No continuity at the discarded endpoints is needed. -/
theorem energy_uniform_two_sided {E : ℝ → ℝ} {D τ E₀ : ℝ}
    (hD : 0 ≤ D) (hτ : 0 < τ) (hE₀ : 0 ≤ E₀) (hinit : E 0 ≤ E₀)
    (hDiff : ∀ t ∈ Ioo (-τ) τ, DifferentiableAt ℝ E t)
    (hSlope : ∀ t ∈ Ioo (-τ) τ, |deriv E t| ≤ D*(1+E t)) :
    ∀ t ∈ Ioo (-τ) τ, E t ≤ (1+E₀)*Real.exp (D*τ) := by
  let s := Ioo (-τ) τ
  have hz : (0:ℝ) ∈ s := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have ha (k t : ℝ) (ht : t ∈ s) :
      HasDerivAt (fun u => Real.exp (k*u)*(1+E u))
        (Real.exp (k*t)*(k*(1+E t)+deriv E t)) t := by
    have hh := ((Real.hasDerivAt_exp (k*t)).comp t ((hasDerivAt_id' t).const_mul k)).mul
      ((hDiff t ht).hasDerivAt.const_add (1:ℝ))
    convert hh using 1
    simp only [Function.comp_apply, mul_one]
    ring
  have hc (k : ℝ) : ContinuousOn (fun u => Real.exp (k*u)*(1+E u)) s :=
    fun t ht => ((ha k t ht).continuousAt).continuousWithinAt
  have hdiff (k : ℝ) : DifferentiableOn ℝ (fun u => Real.exp (k*u)*(1+E u)) (interior s) :=
    fun t ht => ((ha k t (interior_subset ht)).differentiableAt).differentiableWithinAt
  have hpos : AntitoneOn (fun u => Real.exp (-D*u)*(1+E u)) s := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo _ _) (hc (-D)) (hdiff (-D)) (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(ha (-D) t ht').deriv]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (by have h := (le_abs_self (deriv E t)).trans (hSlope t ht'); linarith)
  have hneg : MonotoneOn (fun u => Real.exp (D*u)*(1+E u)) s := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) (hc D) (hdiff D) (fun t ht => ?_)
    have ht' := interior_subset ht
    rw [(ha D t ht').deriv]
    exact mul_nonneg (Real.exp_nonneg _)
      (by have h := (neg_le_abs (deriv E t)).trans (hSlope t ht'); linarith)
  intro t ht
  have hd : -τ < t ∧ t < τ := ht
  have H (k : ℝ) (hk : -k*t ≤ D*τ)
      (h : Real.exp (k*t)*(1+E t) ≤ 1+E 0) : E t ≤ (1+E₀)*Real.exp (D*τ) := by
    have he := mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hinit _)) (Real.exp_nonneg (-k*t))
    rw [← mul_assoc, ← Real.exp_add, show -k*t+k*t=0 by ring, Real.exp_zero, one_mul] at he
    exact (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)).trans
      (he.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hk) (by linarith)))
  by_cases h : 0 ≤ t
  · apply H (-D)
    · rw [neg_neg]; exact mul_le_mul_of_nonneg_left hd.2.le hD
    · simpa using hpos hz ht h
  · apply H D
    · rw [neg_mul, ← mul_neg]
      exact mul_le_mul_of_nonneg_left (by linarith [hd.1]) hD
    · simpa using hneg ht hz (le_of_not_ge h)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.energy_uniform_two_sided
