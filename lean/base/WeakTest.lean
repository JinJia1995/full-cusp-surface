import SobolevData

/-!
# Testing each spatial derivative directly against the field

The last letter appended to a word differentiates its value last.
Integration by parts therefore moves this letter to the test function
first and contributes one minus sign. The resulting formula uses the
reversed word and only the undifferentiated perturbation on the right.

Conversely, the formula for a shorter word can be applied to the
directional derivative of a test function. Comparing with the formula
for the extended word recovers the one-step weak derivative identity.
-/
namespace Cusp.Cartesian
open Strip MeasureTheory
open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakTest (N : ℕ) (J : List (Fin (n+1)) → Point n → E) : Prop :=
  ∀ α, α.length ≤ N+1 → ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ z, ψ z • J α z) = (-1 : ℝ)^α.length •
      ∫ z, Chain.mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α.reverse ψ z • J [] z

variable {N : ℕ} {J : List (Fin (n+1)) → Point n → E}

theorem weak_test_iff : WeakTest N J ↔
    ∀ α, α.length ≤ N → ∀ j : Fin (n+1), WeakPartial (J α) (J (α ++ [j])) (Pi.single j 1) := by
  let d := fun j : Fin (n+1) => (Pi.single j 1 : Point n)
  let test := fun α : List (Fin (n+1)) =>
    ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ z, ψ z • J α z) = (-1 : ℝ)^α.length • ∫ z, Chain.mixed d α.reverse ψ z • J [] z
  have step (α : List (Fin (n+1))) (j : Fin (n+1)) (prior : test α) :
      WeakPartial (J α) (J (α ++ [j])) (d j) ↔ test (α ++ [j]) := by
    refine forall_congr' fun ψ => forall_congr' fun smooth => forall_congr' fun compact => ?_
    have derivative : ContDiff ℝ ∞ (fun z => fderiv ℝ ψ z (d j)) :=
      (contDiff_infty_iff_fderiv.mp smooth).2.clm_apply contDiff_const
    rw [add_eq_zero_iff_eq_neg,prior _ derivative (compact.fderiv_apply ℝ (d j)),
      List.length_append,List.length_singleton,pow_succ',mul_smul,neg_one_smul,
      List.reverse_append,List.reverse_singleton,List.singleton_append,Chain.mixed_cons]
    rfl
  constructor
  · intro data α hα j
    exact (step α j (data α (by omega))).mpr (data (α ++ [j]) (by simpa using hα))
  · intro partials α hα
    change test α
    induction α using List.reverseRecOn with
    | nil =>
      intro ψ _ _
      rw [List.length_nil,pow_zero,one_smul]
      rfl
    | append_singleton α j ih =>
      have len : α.length ≤ N := by simpa using hα
      exact (step α j (ih (by omega))).mp (partials α len j)

variable {period : Fin n → ℝ} {P D₀ : ℝ}

theorem WeakPerturbation.test (data : WeakPerturbation N period P D₀ J) : WeakTest N J :=
  weak_test_iff.mpr data.derivative

theorem WeakPerturbation.of_test
    (square : ∀ α, α.length ≤ N+1 → ∀ K : Set (Point n), IsCompact K →
      MemLp (J α) 2 (volume.restrict K))
    (test : WeakTest N J)
    (periodic : ∀ j : Fin n, ∀ᵐ x ∂volume,
      J [] (x + period j • (Pi.single j.succ 1 : Point n)) = J [] x)
    (outside : ∀ᵐ x ∂volume, D₀ ≤ |x 0-P| → J [] x = 0) :
    WeakPerturbation N period P D₀ J :=
  ⟨square,weak_test_iff.mp test,periodic,outside⟩

end Cusp.Cartesian
