import UniversalPair
import PlaneTests

/-!
# A common index type for comparison charts

The estimates require a fixed index type before the derivative order
is chosen. Forget the proofs attached to a sample and retain its point
and six functions. The resulting type is independent of all bounds.
For a nonempty family a left inverse of this encoding provides a
surjective indexing, so every chart used by a cover remains available.
-/
namespace Cusp.Entry
open Set Frame Normal
noncomputable section

abbrev ChartIndex (ι E : Type) (D : Type*) :=
  D × (D → E) × (D → E) × (D → ℝ) × (D → ℝ) × (D → Q ι E) × (D → Q ι E)

variable {ι κ E : Type} {D I J : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {k N : ℕ} {L : ℝ}

def Sample.encode {dom : JetDomain b A K} (p : Sample e t a y b l A U₀ N L dom) :
    ChartIndex ι E D := (p.x,p.u,p.v,p.φ,p.ψ,p.q,p.r)

theorem Sample.enumerate {dom : JetDomain b A K}
    (ne : Nonempty (Sample e t a y b l A U₀ N L dom)) :
    ∃ r : ChartIndex ι E D → Sample e t a y b l A U₀ N L dom, Function.Surjective r := by
  letI := ne
  have inj : Function.Injective (Sample.encode (e := e) (t := t) (a := a) (y := y)
      (l := l) (U₀ := U₀) (N := N) (L := L) (dom := dom)) := by
    intro p q same
    cases p
    cases q
    simp only [Sample.encode,Prod.mk.injEq] at same
    obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := same
    rfl
  exact ⟨_,(Function.leftInverse_invFun inj).surjective⟩

variable {x : I → D} {u v : I → D → E} {φ ψ : I → D → ℝ} {q q₀ : I → D → Q ι E}

/-- Reindexing keeps the comparison constants and compact sets fixed. -/
def RegularPair.reindex (w : RegularPair e t a y b l A U₀ x k N u v φ ψ q q₀) (r : J → I) :
    RegularPair e t a y b l A U₀ (fun j => x (r j)) k N
      (fun j => u (r j)) (fun j => v (r j)) (fun j => φ (r j)) (fun j => ψ (r j))
      (fun j => q (r j)) (fun j => q₀ (r j)) where
  order := w.order
  label := w.label
  transverse := w.transverse
  actual j := w.actual (r j)
  reference j := w.reference (r j)
  hu j := w.hu (r j)
  hv j := w.hv (r j)
  hφ j := w.hφ (r j)
  hψ j := w.hψ (r j)
  hq j := w.hq (r j)
  hr j := w.hr (r j)
  L := w.L
  left j := w.left (r j)
  right j := w.right (r j)
  c := w.c
  positive := w.positive
  slope j := w.slope (r j)
  along α ha ht j := w.along α ha ht (r j)
  stored α ha ht j := w.stored α ha ht (r j)
  P := w.P
  compact := w.compact
  physical j := w.physical (r j)
  plane j := w.plane (r j)
  hA := w.hA
  hD := w.hD
  B := w.B
  closed := w.closed
  here j := w.here (r j)
  there j := w.there (r j)
  den := w.den
  hR := w.hR

end
end Cusp.Entry

namespace Cusp
open Set Entry Frame Normal SimpleWave Strip

variable {ι E κ : Type} {D I J : Type*} [Fintype ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {K : Set (Q ι E)}
  {n k N : ℕ} {lo up : Point n} {x : I → D}
  {U V : I → D → E} {Φ Ψ : I → D → ℝ} {P Q₀ : I → D → Q ι E}

theorem Reg.PatchCover.reindex {U₀ : E} {o : ℝ → D} {L : Point n →L[ℝ] D}
    {w : RegularPair e t a y b l A U₀ x k N U V Φ Ψ P Q₀}
    {R : Reg.Region e t o L E k N w.L} {j : Fin (n+1)} {plan : Reg.MovingRegion R j}
    {u v : D → E} {X : ℝ → Icc lo up → D} {s : ℝ} {T : Set (Icc lo up)}
    {q : D → Q ι E} {ψ : D → ℝ}
    (p : Reg.PatchCover w plan u v X s T q ψ) {r : J → I} (surj : Function.Surjective r) :
    Reg.PatchCover (w.reindex r) plan u v X s T q ψ := by
  obtain ⟨hs,φ,q₁,cover,inside⟩ := p
  refine ⟨hs,φ,q₁,?_,inside⟩
  intro z hz
  obtain ⟨i,hi⟩ := cover z hz
  obtain ⟨j,rfl⟩ := surj i
  exact ⟨j,hi⟩

theorem StripNorm.PlaneTests.reindex {f : ℝ → E} {speed : ℝ → ℝ} {x₀ : ℝ}
    {ref : Reference b f speed x₀ K} {ax : Axes e t a y θ l lo up ref.r}
    {w : RegularPair e t a y b l A (f x₀) x k N U V Φ Ψ P Q₀}
    {pre aux : Reg.Region e t (Axes.origin e t) ax.L E k N w.L}
    {first : Reg.MovingRegion pre ax.k} {second : Reg.MovingRegion aux ax.k}
    {u₁ v₁ u₂ v₂ W : D → E} {τ v : ℝ}
    (p : StripNorm.PlaneTests ref ax w first second u₁ v₁ u₂ v₂ W τ v)
    {r : J → I} (surj : Function.Surjective r) :
    StripNorm.PlaneTests ref ax (w.reindex r) first second u₁ v₁ u₂ v₂ W τ v := by
  refine ⟨p.initial,p.left,p.right,p.entry.reindex surj,?_⟩
  intro s hs
  obtain ⟨left,right⟩ := p.sides s hs
  exact ⟨left.reindex surj,right.reindex surj⟩

end Cusp
