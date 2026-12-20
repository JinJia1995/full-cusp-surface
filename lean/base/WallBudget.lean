import WallTransfer

/-!
# One initial mass for the entrance and both exterior walls

Each comparison supplies a positive tolerance for its starting mass.
Taking the square root of the smaller tolerance gives a common norm
threshold for the handoff at the entrance.
-/
namespace Cusp.Reg
open FromGraph Normal Strip Set

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B τ : ℝ} {k : Fin (n+1)} {R S : Region e t o L E K N B} {χ : D → ℝ}

/-- All admissible fibers in one moving region satisfy the strict
endpoint inequalities and have positive slope. -/
def WallControl (P : MovingRegion R k) (U V : D → E) (b : Symbols ι E) (γ ε : ℝ) : Prop :=
  ∀ s ∈ Icc R.start R.stop, ∀ a : κ, a ≠ t →
  ∀ (l : D →L[ℝ] ℝ) (U₀ : E) (x : D) (m M : ℝ) (W : D → E) (α β : ℝ),
  WallData P U V s a l b U₀ x m M W α β γ ε →
  branchLabel e a l b U₀ W x m < α ∧ β < branchLabel e a l b U₀ W x M ∧
  ∀ p ∈ Icc m M, 0 < branchSlope e a l b W x p

variable [CompleteSpace E]

set_option maxHeartbeats 1400000 in
theorem wall_budget {P : MovingRegion R k} (Q : MovingRegion S k)
    (j : Handoff R S P τ χ) (b : Symbols ι E) {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p : E) (U V Y Z : D → E), Prepared R S k χ p U V Y Z →
    mass e t N R.lo R.up o L U V 0 ≤ δ^2 →
    WallControl P U V b γ ε ∧ WallControl Q Y Z b γ ε := by
  obtain ⟨δ₁,h₁,first⟩ := P.wall_transfer b hγ he
  obtain ⟨δ₂,h₂,second⟩ := Q.wall_transfer b hγ he
  obtain ⟨δ,hδ,transfer⟩ := handoff_bounds j (Real.sqrt_pos.2 (lt_min h₁ h₂))
  refine ⟨δ,hδ,?_⟩
  intro p U V Y Z sol init
  have h := transfer 1 zero_le_one le_rfl p U V Y Z sol (by rwa [one_mul])
  rw [one_mul,Real.sq_sqrt (lt_min h₁ h₂).le] at h
  exact ⟨first U V sol.first (h.1.trans (min_le_left _ _)),
    second Y Z sol.second (h.2.trans (min_le_right _ _))⟩

end Cusp.Reg
