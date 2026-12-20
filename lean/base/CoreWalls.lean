import WallBudget
import CoreData
import SideMatch

/-!
# Entrance and side comparisons on the physical corridor

At the entrance we compare the whole fiber. At later times the left
interval must straddle the level -R and the right interval the level R.
The chart tests use only physical solutions and the reference graph.
Uniqueness of the inverse on each fiber identifies the charts with any
realization of the same corridor.
-/
namespace Cusp.StripNorm
open Set Frame Chain FromGraph Normal SimpleWave Strip
noncomputable section

variable {ι E κ : Type} {D I : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {n k N : ℕ} {lo up : Point n} {R : ℝ} {x : I → D}
  {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}

/-- The outer inequalities in the ordering of the corridor come
from the two wall tests. Only the middle inequality is prescribed. -/
structure PhysicalTests (ax : Axes e t a y θ l lo up R)
    (w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀)
    {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L}
    (first : Reg.MovingRegion pre ax.k) (second : Reg.MovingRegion aux ax.k)
    (u₁ v₁ u₂ v₂ : D → E) (r : D → Q ι E) (ψ : D → ℝ)
    (C : Corridor) (W : D → E) (t₀ v γ ε : ℝ) : Prop where
  order : ∀ s ∈ Icc t₀ v, C.left s ≤ C.right s
  initial : ∀ z, Reg.WallData first u₁ v₁ t₀ a l b U₀ (ax.point t₀ z)
    (C.m t₀) (C.M t₀) W (-R) R γ ε
  left : ∀ s ∈ Icc t₀ v, ∀ z, Reg.WallData second u₂ v₂ s a l b U₀ (ax.point s z)
    (C.m s) (C.left s) W (-R) (-R) γ ε
  right : ∀ s ∈ Icc t₀ v, ∀ z, Reg.WallData second u₂ v₂ s a l b U₀ (ax.point s z)
    (C.right s) (C.M s) W R R γ ε
  entry : Reg.PhysicalMatch w first u₁ v₁ ax.point t₀ univ r ψ W (C.m t₀) (C.M t₀)
  sides : ∀ s ∈ Icc t₀ v,
    Reg.PhysicalMatch w second u₂ v₂ ax.point s (leftBand ax.k R) r ψ W (C.m s) (C.M s) ∧
    Reg.PhysicalMatch w second u₂ v₂ ax.point s (rightBand ax.k R) r ψ W (C.m s) (C.M s)

variable {ax : Axes e t a y θ l lo up R}
  {w : Entry.RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀}
  {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L}
  {first : Reg.MovingRegion pre ax.k} {second : Reg.MovingRegion aux ax.k}
  {u₁ v₁ u₂ v₂ W : D → E} {r : D → Q ι E} {ψ : D → ℝ}
  {C : Corridor} {t₀ v γ ε : ℝ}

set_option maxHeartbeats 1600000 in
omit [Fintype κ] [DecidableEq κ] in
theorem PhysicalTests.boundary
    (p : PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C W t₀ v γ ε)
    (one : Reg.WallControl first u₁ v₁ b γ ε) (two : Reg.WallControl second u₂ v₂ b γ ε) :
    BoundaryControl ax b U₀ C W t₀ v := by
  have left (s : ℝ) (hs : s ∈ Icc t₀ v) (z : Icc lo up) :=
    two s (p.sides s hs).1.1 a w.label l U₀ (ax.point s z) (C.m s) (C.left s) W
      (-R) (-R) (p.left s hs z)
  have right (s : ℝ) (hs : s ∈ Icc t₀ v) (z : Icc lo up) :=
    two s (p.sides s hs).2.1 a w.label l U₀ (ax.point s z) (C.right s) (C.M s) W
      R R (p.right s hs z)
  refine ⟨?_,?_,?_,?_⟩
  · intro s hs
    let z := Classical.choice ax.nonempty
    exact ⟨(p.left s hs z).order,p.order s hs,(p.right s hs z).order⟩
  · intro z
    exact (one t₀ p.entry.1 a w.label l U₀ (ax.point t₀ z) (C.m t₀) (C.M t₀) W
      (-R) R (p.initial z)).2.2
  · intro s hs z q hq
    rcases hq with hq | hq
    · exact (left s hs z).2.2 q hq
    · exact (right s hs z).2.2 q hq
  · intro s hs z
    exact ⟨(left s hs z).1,(left s hs z).2.1,(right s hs z).1,(right s hs z).2.1⟩

variable [DecidableEq ι] {S : Q ι E → LocalEnergy.Form E} {s Tmax : ℝ}

set_option maxHeartbeats 1800000 in
theorem PhysicalTests.matched
    (p : PhysicalTests ax w first second u₁ v₁ u₂ v₂ r ψ C W t₀ v γ ε)
    (law : CoreLaw ax b S r A U₀ C W t₀ v) (hs : s ∈ Icc t₀ v)
    {h : SliceData e t a y b S ax.point r θ l A U₀ ax.period t₀ s}
    {g : GraphInterval e t a y b S ax.point r l A U₀ ax.period t₀ Tmax}
    (hc : OnCorridor C W h) (ok : Realizes h g) :
    Reg.Matched w first u₁ v₁ ax.point t₀ univ g.q r g.φ ψ g.U ∧
    ∀ τ ∈ Icc t₀ g.stop,
      Reg.Matched w second u₂ v₂ ax.point τ (leftBand ax.k R) g.q r g.φ ψ g.U ∧
      Reg.Matched w second u₂ v₂ ax.point τ (rightBand ax.k R) g.q r g.φ ψ g.U := by
  letI := ax.nonempty
  have hw : g.U = W := ok.physical.trans hc.1
  have root (τ : ℝ) (hτ : τ ∈ Icc t₀ g.stop) (z : Icc lo up) :
      InnerRoot (branchLabel e a l b U₀ W (ax.point τ z)) (C.m τ) (C.M τ)
        (l (ax.point τ z)) (g.φ (ax.point τ z)) := by
    rw [ok.stop] at hτ
    have hz := (ok.inverse τ hτ z).1
    rw [hc.1,hc.2.1,hc.2.2] at hz
    simpa only [Function.comp_apply,(ax.at_point τ z).1] using hz
  have ht : t₀ ∈ Icc t₀ g.stop := ⟨le_rfl,g.time.1⟩
  refine ⟨p.entry.matched g ht hw law.smooth (fun z _ => root t₀ ht z),?_⟩
  intro τ hτ
  have hv : τ ∈ Icc t₀ v := ⟨hτ.1,hτ.2.trans (ok.stop.le.trans hs.2)⟩
  obtain ⟨left,right⟩ := p.sides τ hv
  exact ⟨left.matched g hτ hw law.smooth (fun z _ => root τ hτ z),
    right.matched g hτ hw law.smooth (fun z _ => root τ hτ z)⟩

end
end Cusp.StripNorm
