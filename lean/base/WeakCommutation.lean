import SobolevData

/-!
# Permutation of weak spatial derivatives

For a smooth field it suffices to exchange two adjacent letters.
The weak derivatives become smooth derivatives of the same field
after convolution. Passing to the almost everywhere limit of these
identical regularizations gives equality for every permutation.
-/

namespace Cusp.Chain
open scoped ContDiff

theorem mixed_perm {ι X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (e : ι → X)
    {α β : List ι} (eq : α.Perm β) {f : X → E} (hf : ContDiff ℝ ∞ f) :
    mixed e α f = mixed e β f := by
  induction eq generalizing f with
  | nil => rfl
  | cons i _ ih =>
    rw [mixed_cons, mixed_cons]
    exact ih (Embedding.mixed_smooth e [i] hf)
  | swap i j γ =>
    rw [mixed_cons, mixed_cons, mixed_cons, mixed_cons]
    exact congrArg (mixed e γ) (ValueRate.commute e i [j] hf)
  | trans _ _ first second => exact (first hf).trans (second hf)

end Cusp.Chain

namespace Cusp.Cartesian
open Filter MeasureTheory Strip

variable {n N : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {period : Fin n → ℝ} {P D₀ : ℝ}
  {J : List (Fin (n+1)) → Point n → E}

theorem WeakPerturbation.perm (data : WeakPerturbation N period P D₀ J)
    {α β : List (Fin (n+1))} (hα : α.length ≤ N+1) (eq : α.Perm β) :
    J α =ᵐ[volume] J β := by
  have hβ : β.length ≤ N+1 := eq.length_eq.symm.trans_le hα
  have initial := data.local_integrable [] (by simp)
  have same (i : ℕ) : mollify zero_lt_one i (J α) = mollify zero_lt_one i (J β) := by
    rw [← data.mixed_mollify zero_lt_one i α hα, ← data.mixed_mollify zero_lt_one i β hβ]
    exact Chain.mixed_perm _ eq (mollify_smooth zero_lt_one i initial)
  filter_upwards [mollify_ae zero_lt_one (data.local_integrable α hα),
    mollify_ae zero_lt_one (data.local_integrable β hβ)] with x hx hy
  exact tendsto_nhds_unique_of_eventuallyEq hx hy (Eventually.of_forall fun i => congrFun (same i) x)

end Cusp.Cartesian
