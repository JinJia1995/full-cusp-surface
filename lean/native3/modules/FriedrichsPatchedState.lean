import FriedrichsBoundedStateSystem
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.LocalConstruction
open Set Metric

variable {E X I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

/-- After exact solutions of the extended equation have been patched,
the initial physical range and a uniform spatial gradient bound suffice
to recover the original equation, without any condition on the states of
the separate truncations. The convexity used here is only in time. -/
theorem patched_solution_recovers_original
    (A' A : I → E → E →L[ℝ] E) (U : ℝ → X → E) (dU : I → ℝ → X → E)
    {J : Set ℝ} (hJ : Convex ℝ J) {s t δ : ℝ} (hs : s ∈ J) (ht : t ∈ J)
    {H : Set E} (h0 : ∀ x, U s x ∈ H)
    (hA : ∀ j, EqOn (A' j) (A j) (thickening δ H))
    (M G : I → ℝ) (hM : ∀ j, 0 ≤ M j)
    (hAB : ∀ j y, ‖A' j y‖ ≤ M j)
    (hG : ∀ j, ∀ τ ∈ J, ∀ x, ‖dU j τ x‖ ≤ G j)
    (hPDE : ∀ τ ∈ J, ∀ x, HasDerivWithinAt (fun u => U u x)
      (-(∑ j, A' j (U τ x) (dU j τ x))) J τ)
    (hsmall : (∑ j, M j * G j) * ‖t - s‖ < δ) :
    ∀ x, U t x ∈ thickening δ H ∧ HasDerivWithinAt (fun u => U u x)
      (-(∑ j, A j (U t x) (dU j t x))) J t := by
  intro x
  have hSpeed (τ : ℝ) (hτ : τ ∈ J) :
      ‖-(∑ j, A' j (U τ x) (dU j τ x))‖ ≤ ∑ j, M j * G j := by
    rw [norm_neg]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro j _
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hAB j _) (hG j τ hτ x) (norm_nonneg _) (hM j))
  have hmove := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun τ hτ => hPDE τ hτ x) hSpeed hJ hs ht
  have hmem : U t x ∈ thickening δ H :=
    mem_thickening_iff.mpr ⟨U s x, h0 x, by rw [dist_eq_norm]; exact hmove.trans_lt hsmall⟩
  have hsame : (∑ j, A' j (U t x) (dU j t x)) = ∑ j, A j (U t x) (dU j t x) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j hmem]
  refine ⟨hmem, ?_⟩
  rw [← hsame]
  exact hPDE t ht x

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.patched_solution_recovers_original
