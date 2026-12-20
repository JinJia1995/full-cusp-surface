import LevelStability
import Germ

/-!
# Transfer of the two endpoint inequalities to a physical branch

The two comparison levels are independent. A common periodic
representative places each point in the moving cell. Agreement of
the physical fields in a neighborhood then transfers both the value
and the longitudinal derivative to the branch used on the strip.
-/
namespace Cusp.Reg
open FromGraph Normal Strip Set
open scoped ContDiff

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {k : Fin (n+1)} {R : Region e t o L E K N B}

/-- The reference supplies a margin at each endpoint and a positive
lower bound for the slope on the full interval. -/
structure WallData (P : MovingRegion R k) (U V : D → E) (s : ℝ) (a : κ)
    (l : D →L[ℝ] ℝ) (b : Symbols ι E) (U₀ : E) (x : D) (m M : ℝ)
    (W : D → E) (α β γ ε : ℝ) : Prop where
  order : m ≤ M
  cover : ∀ p ∈ Icc m M, ∃ z ∈ Icc (P.d.left s) (P.d.right s), ∃ Δ : D,
    o s + L z + Δ = x + (p-l x) • e a ∧ Function.Periodic U Δ ∧ Function.Periodic V Δ
  slope : ∀ p ∈ Icc m M, γ ≤ branchSlope e a l b V x p
  left : branchLabel e a l b U₀ V x m ≤ α - ε
  right : β + ε ≤ branchLabel e a l b U₀ V x M
  related : ∀ p ∈ Icc m M, Related κ n W U (x + (p-l x) • e a)
  smooth : ContDiff ℝ ∞ W

variable [CompleteSpace E]

set_option maxHeartbeats 1800000 in
theorem MovingRegion.wall_transfer (P : MovingRegion R k) (b : Symbols ι E)
    {γ ε : ℝ} (hγ : 0 < γ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ →
    ∀ s ∈ Icc R.start R.stop, ∀ a : κ, a ≠ t →
    ∀ (l : D →L[ℝ] ℝ) (U₀ : E) (x : D) (m M : ℝ) (W : D → E) (α β : ℝ),
    WallData P U V s a l b U₀ x m M W α β γ ε →
    branchLabel e a l b U₀ W x m < α ∧ β < branchLabel e a l b U₀ W x M ∧
    ∀ p ∈ Icc m M, 0 < branchSlope e a l b W x p := by
  obtain ⟨δ,hd,close⟩ := P.level_closeness b.ℓ (lt_min (half_pos he) (half_pos hγ))
  refine ⟨δ,hd,?_⟩
  intro U V sol init s hs a ha l U₀ x m M W α β h
  have err (p : ℝ) (hp : p ∈ Icc m M) :
      |branchLabel e a l b U₀ W x p - branchLabel e a l b U₀ V x p| ≤ ε/2 ∧
      |branchSlope e a l b W x p - branchSlope e a l b V x p| ≤ γ/2 := by
    obtain ⟨z,hz,Δ,eq,hu,hv⟩ := h.cover p hp
    have test := close U V sol init s hs z hz Δ hu hv
    have same := (h.related p hp).germ h.smooth sol.regular.hu
    unfold branchLabel branchSlope
    rw [same.eq_of_nhds,(Germ.mixed_eventuallyEq e [a] same).eq_of_nhds,
      ← eq,map_sub,map_sub,sub_sub_sub_cancel_right]
    exact ⟨(test [] (by simp) (by simp)).trans (min_le_left _ _),
      (test [a] (by simp) (by simp [Ne.symm ha])).trans (min_le_right _ _)⟩
  refine ⟨?_,?_,?_⟩
  · linarith only [he,h.left,(abs_le.mp (err m (left_mem_Icc.mpr h.order)).1).2]
  · linarith only [he,h.right,(abs_le.mp (err M (right_mem_Icc.mpr h.order)).1).1]
  · intro p hp
    linarith only [hγ,h.slope p hp,(abs_le.mp (err p hp).2).1]

end Cusp.Reg
