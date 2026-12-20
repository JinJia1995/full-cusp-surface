import CompactRoots
import LevelStability
import JetCloseness
import PlaneCell

/-!
# A smooth inverse on a regular comparison arc

Choose the initial mass threshold before the arc and the time are
specified. The physical comparison gives strict inequalities at both
endpoints and positive slope on every fiber. Uniqueness identifies the
roots used in the displacement estimate with the smooth selection and
the prescribed reference position.
-/
namespace Cusp.Reg
open Set Filter FromGraph Normal Strip
open scoped ContDiff Topology

variable {D ι : Type*} {κ E : Type} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {n K N : ℕ} {e : κ → D} {t : κ} {o : ℝ → D} {L : Point n →L[ℝ] D}
  {B : ℝ} {k : Fin (n+1)} {R : Region e t o L E K N B}

theorem MovingRegion.arc_roots (P : MovingRegion R k) (b : Symbols ι E)
    {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R k U V →
    mass e t N R.lo R.up o L U V R.start ≤ δ^2 →
    ∀ s ∈ Icc R.start R.stop, ∀ a : κ, a ≠ t →
    ∀ (l : D →L[ℝ] ℝ) (U₀ : E) (C : Set D) (m M : ℝ) (ψ : D → ℝ),
    IsCompact C → m ≤ M →
    (∀ x ∈ C, ∀ p ∈ Icc m M, ∃ z ∈ Icc (P.d.left s) (P.d.right s),
      o s + L z = x + (p-l x) • e a) →
    (∀ x ∈ C, ∀ p ∈ Icc m M, 1 ≤ branchSlope e a l b V x p) →
    (∀ x ∈ C, branchLabel e a l b U₀ V x m + ε ≤ l x ∧
      l x ≤ branchLabel e a l b U₀ V x M - ε) →
    (∀ x ∈ C, ψ x ∈ Icc m M ∧ branchLabel e a l b U₀ V x (ψ x) = l x) →
    ∃ Φ : D → ℝ, ContDiff ℝ ∞ Φ ∧ ∀ x ∈ C,
      (∀ᶠ z in 𝓝 x, InnerRoot (branchLabel e a l b U₀ U z) m M (l z) (Φ z)) ∧
      |Φ x-ψ x| ≤ ε := by
  obtain ⟨δ,hd,compare⟩ := P.level_stability b zero_lt_one he
  refine ⟨Real.sqrt δ,Real.sqrt_pos.mpr hd,?_⟩
  intro U V sol init s hs a ha l U₀ C m M ψ compact ord cover slope margin ref
  rw [Real.sq_sqrt hd.le] at init
  have point (x : D) (hx : x ∈ C) :=
    compare U V sol init s hs a ha l U₀ x m M ord (cover x hx) (slope x hx)
      (margin x hx).1 (margin x hx).2
  have bounds (x : D) (hx : x ∈ C) : m ≤ M ∧ branchLabel e a l b U₀ U x m < l x ∧
      l x < branchLabel e a l b U₀ U x M :=
    ⟨ord,(point x hx).2.1,(point x hx).2.2.1⟩
  have pos (x : D) (hx : x ∈ C) (p : ℝ) (hp : p ∈ Icc m M) :
      0 < branchSlope e a l b U x p := (half_pos zero_lt_one).trans_le ((point x hx).1 p hp)
  obtain ⟨Φ,smooth,roots⟩ := compact_roots compact sol.regular.hu bounds pos
  refine ⟨Φ,smooth,?_⟩
  intro x hx
  refine ⟨roots x hx,?_⟩
  obtain ⟨u,v,hu,hv,err⟩ := (point x hx).2.2.2
  have root := (roots x hx).self_of_nhds
  rw [hu.2.2 _ (Ioo_subset_Icc_self root.1) root.2.1,hv.2.2 _ (ref x hx).1 (ref x hx).2]
  rwa [div_one] at err

end Cusp.Reg
