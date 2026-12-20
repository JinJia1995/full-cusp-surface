import Embedding
import WeakUnique
import MollifierLimit
import CartesianAxes

/-!
# Weak spatial derivatives on the cylinder

The empty word gives the perturbation. Appending a letter takes one
distributional derivative in that direction on the covering space.
This formulation tests across the faces of a period cell. No condition
on smooth approximants enters the definition.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

structure WeakPerturbation (N : ℕ) (period : Fin n → ℝ) (P D₀ : ℝ)
    (J : List (Fin (n+1)) → Point n → E) : Prop where
  square : ∀ α, α.length ≤ N+1 → ∀ K : Set (Point n), IsCompact K →
    MemLp (J α) 2 (volume.restrict K)
  derivative : ∀ α, α.length ≤ N → ∀ j : Fin (n+1),
    WeakPartial (J α) (J (α ++ [j])) (Pi.single j 1)
  periodic : ∀ j : Fin n, ∀ᵐ x ∂volume,
    J [] (x + period j • (Pi.single j.succ 1 : Point n)) = J [] x
  outside : ∀ᵐ x ∂volume, D₀ ≤ |x 0-P| → J [] x = 0

variable {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J J' : List (Fin (n+1)) → Point n → E}

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.local_integrable (data : WeakPerturbation N period P D₀ J)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) : LocallyIntegrable (J α) volume :=
  (local_square_integrable (J α) (data.square α hα)).1

theorem WeakPerturbation.unique (data : WeakPerturbation N period P D₀ J)
    (other : WeakPerturbation N period P D₀ J') (eq : J [] =ᵐ[volume] J' [])
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) : J α =ᵐ[volume] J' α := by
  induction α using List.reverseRecOn with
  | nil => exact eq
  | append_singleton α j ih =>
    have sz : α.length ≤ N := by simpa using hα
    exact (data.derivative α sz j).unique (other.derivative α sz j)
      (ih (by omega)) (data.local_integrable _ hα) (other.local_integrable _ hα)

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.mixed_mollify (data : WeakPerturbation N period P D₀ J)
    {r : ℝ} (hr : 0 < r) (i : ℕ) (α : List (Fin (n+1))) (hα : α.length ≤ N+1) :
    Chain.mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α
      (mollify hr i (J [])) = mollify hr i (J α) := by
  induction α using List.reverseRecOn with
  | nil => rfl
  | append_singleton α j ih =>
    have sz : α.length ≤ N := by simpa using hα
    rw [Embedding.mixed_append, ih (by omega)]
    funext x
    exact (data.derivative α sz j).convolve
      (data.local_integrable α (by omega)) (data.local_integrable _ hα) (kernel hr i)
      (smoothingBump n hr i).contDiff_normed (smoothingBump n hr i).hasCompactSupport_normed x

end
end Cusp.Cartesian
