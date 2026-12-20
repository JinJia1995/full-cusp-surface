import ReferenceMargin
import EarlyRestart
import LocalEvolution
import CylinderSolve

/-!
# Changing the spatial comparison constant

The comparison constant bounds the derivatives of the reference field.
It does not enter the physical equation, the state domain, the spatial
mass or the time intervals. Thus we may fix the local existence results
first, choose the constant after constructing the reference, and retain
the same physical solutions when returning to the original regions.
-/
namespace Cusp.Reg
open Set Normal SimpleWave Strip MeasureTheory

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L M : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre aux : Region e t (Axes.origin e t) ax.L E k N L}
  {ν s T r η p d : ℝ} {Ω outer : Set E} {m : Measure (ℝ × Icc lo up)}
  {base f g U V field : D → E}

def MovingRegion.raiseLevel {o : ℝ → D} {P : Point n →L[ℝ] D}
    {pre : Region e t o P E k N L} {j : Fin (n+1)}
    (first : MovingRegion pre j) (hM : 0 ≤ M) : MovingRegion (pre.withLevel M hM) j :=
  ⟨first.d, first.speed⟩

theorem Geometry.raiseLevel [Fintype ι] (geo : Geometry ax pre b A ν) (hM : 0 ≤ M) :
    Geometry ax (pre.withLevel M hM) b A ν :=
  ⟨geo.span, geo.law, geo.speed, geo.nonneg⟩

theorem lowerSegment (hM : 0 ≤ M) (seg : Segment ax (pre.withLevel M hM) f s U) :
    Segment ax pre f s U := by
  obtain ⟨ε,pos,tube⟩ := seg.padded
  exact ⟨⟨ε,pos,tube.smooth,tube.per,tube.phys⟩,seg.trace⟩

theorem lowerEvolution [Fintype ι] (hM : 0 ≤ M)
    (ev : Evolution ax (aux.withLevel M hM) b A Ω s T r U field) :
    Evolution ax aux b A Ω s T r U field :=
  ⟨ev.start,ev.positive,ev.last,ev.maximal,ev.smooth,ev.per,ev.early,ev.seam,ev.phys⟩

variable [Fintype κ] [DecidableEq κ]

theorem LocalTheory.raiseLevel [Fintype ι] (lc : LocalTheory ax aux b A Ω m base)
    (hM : 0 ≤ M) : LocalTheory ax (aux.withLevel M hM) b A Ω m base := by
  refine ⟨lc.inside,lc.unique,?_⟩
  intro H compact inside B nonneg
  obtain ⟨τ,pos,step⟩ := lc.solve H compact inside B nonneg
  refine ⟨τ,pos,?_⟩
  intro q W smooth per range finite total
  obtain ⟨Y,tube,trace,states⟩ := step q W smooth per range finite total
  exact ⟨Y,⟨tube.smooth,tube.per,tube.phys⟩,trace,states⟩

theorem raiseNeighbor (near : NeighborSolve ax aux g outer m base) (hM : 0 ≤ M) :
    NeighborSolve ax (aux.withLevel M hM) g outer m base := by
  obtain ⟨δ,B,pos,step⟩ := near
  refine ⟨δ,B,pos,?_⟩
  intro W smooth per outside room small
  obtain ⟨ε,he,Y,tube,rest⟩ := step W smooth per outside room small
  exact ⟨ε,he,Y,⟨tube.smooth,tube.per,tube.phys⟩,rest⟩

theorem raiseEarly (solve : EarlySolve ax pre V η p d ν) (hM : 0 ≤ M) :
    EarlySolve ax (pre.withLevel M hM) V η p d ν := by
  obtain ⟨ρ,pos,step⟩ := solve
  refine ⟨ρ,pos,?_⟩
  intro q hq W smooth per outside room small
  obtain ⟨Y,tube,trace⟩ := step q hq W smooth per outside room small
  exact ⟨Y,⟨tube.smooth,tube.per,tube.phys⟩,trace⟩

end Cusp.Reg
