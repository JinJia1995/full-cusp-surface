import PrefixTrace
import ZerothUniqueness

/-!
# The maximal time among classical solutions

The competing solution is specified entirely in Cartesian coordinates.
On each closed subinterval its states lie in some compact subset of
the physical domain and its spatial first derivatives stay bounded
on each finite box, uniformly as time tends to zero from above.
Neither a sequence of approximants nor a singular path is required.
-/
namespace Cusp.Cartesian
open Set Filter SimpleWave StripNorm MeasureTheory
open scoped ContDiff Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def ClassicalFlow (period : Fin n → ℝ) (A : E → E →L[ℝ] E)
    (D : Fin n → E → E →L[ℝ] E) (Ω : Set E) (T : ℝ) (U : Space n → E) : Prop :=
  ∀ b ∈ Ico 0 T, ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧ ClassicalSlab period A D H 0 b U

/-- Times and solutions are compared using only the initial L² class
on finite boxes, equivalently equality almost everywhere on the cover. -/
def ClassicalLifespan (period : Fin n → ℝ) (A : E → E →L[ℝ] E)
    (D : Fin n → E → E →L[ℝ] E) (Ω : Set E) (T : ℝ) (U : Space n → E) : Prop :=
  0 < T ∧ ClassicalFlow period A D Ω T U ∧
    ∀ S : ℝ, 0 < S → ∀ V : Space n → E, ClassicalFlow period A D Ω S V →
      (∀ᵐ z ∂volume, U (spatial n z) = V (spatial n z)) →
      S ≤ T ∧ ∀ x, time n x ∈ Ico 0 S → U x = V x

variable [FiniteDimensional ℝ E] {R : ℝ} {period : Fin n → ℝ}
  {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {s T S ε m M J₀ Lp : ℝ}
  {U V : Space n → E}

theorem ClassicalFlow.agree (hr : 0 < R) (hp : ∀ i, 0 < period i)
    (sys : Branch.Symmetric A D B Ω)
    (u : ClassicalFlow period A D Ω T U) (v : ClassicalFlow period A D Ω S V)
    (ae : ∀ᵐ z ∂volume, U (spatial n z) = V (spatial n z)) :
    ∀ x, time n x ∈ Ico 0 T → time n x < S → U x = V x := by
  intro x hx lt
  obtain ⟨H,hH,safe,first⟩ := u _ hx
  obtain ⟨K,hK,inside,second⟩ := v _ ⟨hx.1,lt⟩
  exact slab_unique hr hp sys (hH.union hK) (union_subset safe inside)
    (first.enlarge subset_union_left) (second.enlarge subset_union_right)
    (slab_trace_eq first second hx.1 ae) x ⟨hx.1,le_rfl⟩

theorem ClassicalFlow.lifespan {hr : 0 < R} {hp : ∀ i, 0 < period i}
    (u : ClassicalFlow period A D Ω T U) (sys : Branch.Symmetric A D B Ω)
    (hs : 0 < s) (lt : s < T)
    (path : SingularPath (axes hr period hp) U s T ε m M J₀ Lp) :
    ClassicalLifespan period A D Ω T U := by
  have pos := hs.trans lt
  refine ⟨pos,u,?_⟩
  intro S _ V v same
  have equal := u.agree hr hp sys v same
  have le : S ≤ T := by
    by_contra! h
    obtain ⟨_,_,_,slab⟩ := v T ⟨pos.le,h⟩
    obtain ⟨z,p,_,no⟩ := path.no_extension lt
    have here : time n ((axes hr period hp).labelLine T z p) ∈ Ioc 0 T := by
      rw [((axes hr period hp).labelLine_coord T z p).1]
      exact ⟨pos,le_rfl⟩
    apply no V (slab.pde _ here).1
    exact Eventually.of_forall fun x hx =>
      (equal x ⟨(hs.trans hx.1).le,hx.2⟩ (hx.2.trans h)).symm
  exact ⟨le,fun x hx => equal x ⟨hx.1,hx.2.trans_le le⟩ hx.2⟩

end Cusp.Cartesian
