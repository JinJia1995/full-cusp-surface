import CoreWalls
import Germ

/-!
# The physical equation at an entrance or side root

The matched chart supplies a solution on a physical neighborhood of
its own inverse point. Strict increase identifies this point with the
prescribed root. Local equality of the two physical fields then gives
equality of their first derivatives on a neighborhood of the same point.
-/
namespace Cusp.Reg
open Entry FromGraph Frame Strip Chain Set Filter
open scoped ContDiff Topology
noncomputable section

variable {D I : Type*} {κ E ι : Type} [DecidableEq κ] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t a : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D}
  {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q q₀ : I → D → Q ι E}
  {k : Fin (n+1)} {w : RegularPair e t a y b l A U₀ x K N u v φ ψ q q₀}
  {R : Region e t o L E K N w.L} {P : MovingRegion R k}
  {U V W : D → E} {X : ℝ → Icc lo up → D} {τ m M : ℝ} {T : Set (Icc lo up)}
  {r : D → Q ι E} {Ψ : D → ℝ}

set_option maxHeartbeats 1200000 in
theorem PhysicalMatch.equation (h : PhysicalMatch w P U V X τ T r Ψ W m M)
    (smooth : ContDiff ℝ ∞ W) (z : Icc lo up) (hz : z ∈ T) (p : ℝ) (hp : p ∈ Ioo m M)
    (eq : branchLabel e a l b U₀ W (X τ z) p = l (X τ z))
    (pos : ∀ q ∈ Icc m M, 0 < branchSlope e a l b W (X τ z) q) :
    ∀ᶠ x in 𝓝 (X τ z + (p-l (X τ z)) • e a), mixed e [t] W x +
      A (W x) (mixed e [a] W x) + (∑ i, b.D i (W x) (mixed e [y i] W x)) = 0 := by
  obtain ⟨_,Φ₁,Ψ₁,Q₁,Q₀,cover,_,_,align⟩ := h
  obtain ⟨i,hi,hu,_,hφ,_,hq,hr⟩ := cover z hz
  obtain ⟨_,_,_,_,_,here,rel,_⟩ := align z hz
  have act := w.actual i
  have hU := w.hu i
  rw [hi,hu,hφ,hq,hr] at act
  rw [hu] at hU
  have germ := rel.germ smooth hU
  have root : branchLabel e a l b U₀ W (X τ z) (Φ₁ (X τ z)) = l (X τ z) := by
    have pull : (Q₁ (X τ z)).1 = U (graphMap e a l Φ₁ (X τ z)) := act.physical.pull.eq_of_nhds
    change b.ℓ (W (graphMap e a l Φ₁ (X τ z)) - U₀) = l (X τ z)
    rw [germ.eq_of_nhds,← pull,act.label.self_of_nhds]
  have mono : StrictMonoOn (branchLabel e a l b U₀ W (X τ z)) (Icc m M) :=
    branch_strict (fun q _ => branch_deriv smooth _ q) pos
  have same : p = Φ₁ (X τ z) :=
    mono.injOn (Ioo_subset_Icc_self hp) here (eq.trans root.symm)
  rw [same]
  filter_upwards [act.physical.solution,germ.eventuallyEq_nhds] with v hv he
  have hd (j : κ) : mixed e [j] W v = mixed e [j] U v :=
    (Germ.mixed_eventuallyEq e [j] he).eq_of_nhds
  simpa only [hd,he.eq_of_nhds] using hv.2

end
end Cusp.Reg
