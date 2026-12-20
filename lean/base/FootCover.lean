import ConeStrip

/-!
# Dependence on a prescribed part of a time slice

Two comparison domains cover a neighborhood of the point under
consideration. If their bases lie in a set where the data agree,
each domain gives an exterior comparison.
-/
namespace Cusp.Reg
open Set Filter
open scoped Topology

variable {D : Type*} {E κ : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n : ℕ} {u v : D → E} {x : D} {B B' : Set D}

def FootCover (κ : Type) (n : ℕ) (u v : D → E) (x : D) (B : Set D) : Prop :=
  ∃ p q : ConeDomain κ n u v,
    (∀ z ∈ Icc p.lo p.up, p.o p.a + p.L z ∈ B) ∧
    (∀ z ∈ Icc q.lo q.up, q.o q.a + q.L z ∈ B) ∧
    ∀ᶠ y in 𝓝 x, p.contains y ∨ q.contains y

theorem FootCover.related (cover : FootCover κ n u v x B) (same : Set.EqOn u v B) :
    Related κ n u v x := by
  obtain ⟨p,q,hp,hq,near⟩ := cover
  exact Or.inr ⟨⟨p,fun z hz => same (hp z hz)⟩,⟨q,fun z hz => same (hq z hz)⟩,near⟩

theorem FootCover.mono (cover : FootCover κ n u v x B) (sub : B ⊆ B') :
    FootCover κ n u v x B' := by
  obtain ⟨p,q,hp,hq,near⟩ := cover
  exact ⟨p,q,fun z hz => sub (hp z hz),fun z hz => sub (hq z hz),near⟩

end Cusp.Reg
