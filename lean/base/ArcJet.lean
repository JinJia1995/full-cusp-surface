import ArcCell
import JetCloseness
import JetSegment

/-!
# Spatial jets at two positions of a comparison arc

We compare the solutions at the first position and then transport
only the reference jet to the second position. The initial mass
controls the first error. The bound for two spatial derivatives of
the reference solution controls the second error.
-/
namespace Cusp.Reg
open Set Chain FromGraph SimpleWave Strip

variable {D : Type*} {ι κ E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R₀ B : ℝ}

theorem BoxContains.word {ax : Axes e t a y θ l lo up R₀}
    {R : Region e t (Axes.origin e t) ax.L E k N B} {P : MovingRegion R ax.k}
    {s m M : ℝ} {U V : D → E} (h : BoxContains ax P s m M)
    (sol : Live R ax.k U V) (hs : s ∈ Icc R.start R.stop) (z : Icc lo up)
    (p : ℝ) (hp : p ∈ Icc m M) (α : List κ) (hlen : α.length ≤ N+2) (ht : t ∉ α) :
    ‖mixed e α V (ax.labelLine s z p)‖ ≤ B := by
  obtain ⟨u,hu,loc⟩ := h.cover z p hp
  have ref := P.reference_word sol s hs u hu 0 (fun x => by rw [add_zero]) α hlen ht
  rwa [add_zero,loc] at ref

variable [Fintype κ] [DecidableEq κ] [Fintype ι] [CompleteSpace E]

theorem MovingRegion.arc_jet (ax : Axes e t a y θ l lo up R₀)
    {R : Region e t (Axes.origin e t) ax.L E k N B} (P : MovingRegion R ax.k)
    {η σ : ℝ} (he : 0 < η) (small : B*σ ≤ η/2) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (U V : D → E), Live R ax.k U V →
      mass e t N R.lo R.up (Axes.origin e t) ax.L U V R.start ≤ δ^2 →
      ∀ s ∈ Icc R.start R.stop, ∀ m M, BoxContains ax P s m M →
      ∀ z : Icc lo up, ∀ p ∈ Icc m M, ∀ q ∈ Icc m M, |p-q| ≤ σ →
      ‖spatialJet e a y U (ax.labelLine s z p) - spatialJet e a y V (ax.labelLine s z q)‖ ≤ η := by
  obtain ⟨δ,hδ,estimate⟩ := P.jet_closeness a y ax.spatial.1 ax.spatial.2 (half_pos he)
  refine ⟨δ,hδ,?_⟩
  intro U V sol init s hs m M box z p hp q hq hpq
  obtain ⟨u,hu,loc⟩ := box.cover z p hp
  have same := estimate U V sol init s hs u hu 0 (fun x => by rw [add_zero])
    (fun x => by rw [add_zero])
  rw [add_zero,loc] at same
  have move := Entry.jet_segment (e := e) (x := ax.point s z) (l := l) (L := B)
    sol.regular.hv ax.spatial.1 ax.spatial.2
    (fun r hr α hα ht => box.word sol hs z r hr α (by omega) ht) hp hq
  have hB : 0 ≤ B := R.sys.nonneg.trans R.size
  have second := move.trans ((mul_le_mul_of_nonneg_left hpq hB).trans small)
  have tri := dist_triangle (spatialJet e a y U (ax.labelLine s z p))
    (spatialJet e a y V (ax.labelLine s z p)) (spatialJet e a y V (ax.labelLine s z q))
  simp only [dist_eq_norm] at tri
  exact tri.trans ((add_le_add same second).trans_eq (add_halves η))

end Cusp.Reg
