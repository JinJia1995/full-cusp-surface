import LevelInterval
import Germ
import ConeStrip

/-!
# Identifying a side chart from physical data

The side chart is fixed before inversion. A single point of agreement
of the physical germs identifies its position by uniqueness. At that
point the reciprocal identity for the constructed graph gives the sign
of the derivative. No sign test on the perturbed side chart is needed.
-/
namespace Cusp.Reg
open Entry FromGraph Frame StripNorm Strip Chain Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

variable {D I : Type*} {κ E ι : Type} [DecidableEq κ] [Fintype κ] [Fintype ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n K N : ℕ} {lo up : Point n} {e : κ → D} {t a : κ}
  {o : ℝ → D} {L : Point n →L[ℝ] D}
  {y : ι → κ} {b : Normal.Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q r : I → D → Q ι E}
  {k : Fin (n+1)}

/-- The chart cover, the image inclusion and the comparison intervals
are prescribed using the physical fields. Only the reference graph
enters this condition. -/
def PhysicalMatch (w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r)
    {R : Region e t o L E K N w.L} (P : MovingRegion R k) (U V : D → E)
    (X : ℝ → Icc lo up → D) (τ : ℝ) (T : Set (Icc lo up))
    (r₀ : D → Q ι E) (Ψ : D → ℝ) (W : D → E) (m M : ℝ) : Prop :=
  τ ∈ Icc R.start R.stop ∧
  ∃ (Φ₁ Ψ₁ : D → ℝ) (Q₁ Q₀ : D → Q ι E),
    (∀ z ∈ T, ∃ i, x i = X τ z ∧ u i = U ∧ v i = V ∧ φ i = Φ₁ ∧ ψ i = Ψ₁ ∧
      q i = Q₁ ∧ r i = Q₀) ∧
    sliceMap k (o τ) L l Φ₁ '' (Subtype.val '' T) ⊆ Icc (P.d.left τ) (P.d.right τ) ∧
    ContDiff ℝ ∞ Ψ ∧
    (∀ z ∈ T, let y₀ := X τ z
      ∃ (W₀ : D → E) (d D' : ℝ),
        ChartData e t a y b r₀ r₀ Ψ l W₀ A U₀ y₀ ∧ ContDiff ℝ ∞ W₀ ∧
        Φ₁ y₀ ∈ Icc m M ∧ Related κ n W U (graphMap e a l Φ₁ y₀) ∧
        Related κ n W₀ V (graphMap e a l Ψ y₀) ∧
        Ψ y₀ ∈ Icc d D' ∧ Ψ₁ y₀ ∈ Icc d D' ∧
        (∀ p ∈ Icc d D', 0 < branchSlope e a l b V y₀ p))

variable [DecidableEq ι] [Nonempty (Icc lo up)]
  {w : RegularPair e t a y b l A U₀ x K N u v φ ψ q r}
  {R : Region e t o L E K N w.L} {P : MovingRegion R k}
  {U V W : D → E} {X : ℝ → Icc lo up → D} {τ m M : ℝ} {T : Set (Icc lo up)}
  {r₀ : D → Q ι E} {Ψ : D → ℝ} {S : Q ι E → LocalEnergy.Form E}
  {period : ι → D} {t₀ Tmax : ℝ}

set_option maxHeartbeats 1200000 in
theorem PhysicalMatch.matched (h : PhysicalMatch w P U V X τ T r₀ Ψ W m M)
    (g : GraphInterval e t a y b S X r₀ l A U₀ period t₀ Tmax)
    (ht : τ ∈ Icc t₀ g.stop) (hW : g.U = W) (smooth : ContDiff ℝ ∞ W)
    (roots : ∀ z ∈ T, let x := X τ z
      InnerRoot (branchLabel e a l b U₀ W x) m M (l x) (g.φ x)) :
    Matched w P U V X τ T g.q r₀ g.φ Ψ g.U := by
  obtain ⟨hτ,Φ₁,Ψ₁,Q₁,Q₀,cover,inside,hΨ,align⟩ := h
  have hΦ := (g.eqn τ ht (Classical.arbitrary (Icc lo up))).position
  refine ⟨hτ,Φ₁,Ψ₁,Q₁,Q₀,cover,inside,hW.symm ▸ smooth,hΦ,hΨ,?_⟩
  intro z hz
  obtain ⟨i,hi,hu,_,hφ,_,hq,hr⟩ := cover z hz
  obtain ⟨W₀,d,D',ref,h₀,here,rel,other,left,right,rate⟩ := align z hz
  have act := w.actual i
  have hU := w.hu i
  rw [hi,hu,hφ,hq,hr] at act
  rw [hu] at hU
  have root : branchLabel e a l b U₀ W (X τ z) (Φ₁ (X τ z)) = l (X τ z) := by
    have pull : (Q₁ (X τ z)).1 = U (graphMap e a l Φ₁ (X τ z)) := act.physical.pull.eq_of_nhds
    change b.ℓ (W (graphMap e a l Φ₁ (X τ z)) - U₀) = l (X τ z)
    rw [(rel.germ smooth hU).eq_of_nhds,← pull,act.label.self_of_nhds]
  have eq := (roots z hz).2.2 _ here root
  have here' : Related κ n g.U U (graphMap e a l g.φ (X τ z)) := by
    rw [hW]
    unfold graphMap
    rw [← eq]
    exact rel
  have data := g.eqn τ ht z
  have sg : ContDiff ℝ ∞ g.U := hW.symm ▸ smooth
  have he : (g.q (X τ z)).2.1.1 * branchSlope e a l b U (X τ z) (g.φ (X τ z)) = 1 := by
    change _ * b.ℓ (mixed e [a] U (graphMap e a l g.φ (X τ z))) = _
    rw [← (Germ.mixed_eventuallyEq e [a] (here'.germ sg hU)).eq_of_nhds]
    exact (data.chart.entry_reciprocal hΦ sg).self_of_nhds
  refine ⟨data.chart,W₀,g.φ (X τ z),g.φ (X τ z),d,D',ref,h₀,here',other,
    ⟨le_rfl,le_rfl⟩,⟨eq.ge,eq.le⟩,?_,left,right,rate⟩
  intro p hp
  rw [le_antisymm hp.2 hp.1]
  exact pos_of_mul_pos_right (zero_lt_one.trans_eq he.symm) data.positive.le

end
end Cusp.Reg
