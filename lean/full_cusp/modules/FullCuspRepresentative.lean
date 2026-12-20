import FullCuspMaximal

/-!
# The maximal domain depends only on the almost everywhere initial data

A development records the initial trace using a function defined on the
entire space-time. The definition evaluates this function only at time
zero. Its restriction to that slice is continuous because it agrees there
with the solution of the development. Consequently, the almost everywhere
identity with the weak datum determines the trace at every spatial point.

The union below is taken over all representatives and all their developments.
No regularity assumption is imposed on a representative away from time zero.
-/

namespace Cusp.FullClock
open Set Cartesian MeasureTheory FullBoundary FullAtlas
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω K : Set E} {f : ℝ → E}
  {J : Init E} {U V : Space 2 → E} {R : Y 2 → ℝ} {Z : Chart U R}

/-- Both traces on the initial slice are continuous. Neither the weak
datum nor an arbitrary representative has to be continuous on space-time. -/
theorem Solution.trace_of_development (sol : Solution A D f J K R U)
    (d : Development (physicalProblem A D B Ω V))
    (trace : ∀ᵐ z ∂volume, V (spatial 2 z) = f (z 0) + J [] z)
    (x : Space 2) (hx : time 2 x = 0) : d.sol x = U x := by
  have hd : Continuous (d.sol ∘ spatial 2) :=
    d.cont.comp_continuous (spatial 2).continuous (fun z => d.initial _ rfl)
  have hu : Continuous (U ∘ spatial 2) :=
    sol.classical.smooth.continuousOn.comp_continuous (spatial 2).continuous
      (fun z => ⟨le_rfl,sol.positive _⟩)
  have h : d.sol ∘ spatial 2 =ᵐ[volume] U ∘ spatial 2 := by
    filter_upwards [trace,sol.trace] with z hv hU
    exact (d.trace (spatial 2 z) rfl).trans (hv.trans hU.symm)
  have all := (hd.ae_eq_iff_eq volume hu).mp h
  let z : Strip.Point 2 := fun j => x (some j)
  have rep : spatial 2 z = x := by
    ext j
    cases j with
    | none => exact hx.symm
    | some j => rfl
  exact rep ▸ congrFun all z

/-- The physical cone, domain, and solution are kept fixed. Only the
identification of the initial trace changes. -/
def change_trace (d : Development (physicalProblem A D B Ω V))
    (trace : ∀ x, time 2 x = 0 → d.sol x = U x) :
    Development (physicalProblem A D B Ω U) where
  dom := d.dom
  sol := d.sol
  nonneg := d.nonneg
  relative := d.relative
  initial := d.initial
  segment := d.segment
  periodic := d.periodic
  shift := d.shift
  safe := d.safe
  trace := trace
  smooth := d.smooth
  solves := d.solves
  complete := d.complete

def Solution.on_trace (sol : Solution A D f J K R U)
    (d : Development (physicalProblem A D B Ω V))
    (trace : ∀ᵐ z ∂volume, V (spatial 2 z) = f (z 0) + J [] z) :
    Development (physicalProblem A D B Ω U) :=
  change_trace d (sol.trace_of_development d trace)

/-- A representative admitting a development has the same pointwise
initial values as the incoming solution. In particular the greatest
developments agree, including beyond the incoming chart. -/
theorem Solution.same_greatest (sol : Solution A D f J K R U)
    {d : Development (physicalProblem A D B Ω U)}
    {e : Development (physicalProblem A D B Ω V)}
    (trace : ∀ᵐ z ∂volume, V (spatial 2 z) = f (z 0) + J [] z)
    (hd : Greatest d) (he : Greatest e) : d.dom = e.dom ∧ EqOn d.sol e.sol d.dom := by
  have back : ∀ x, time 2 x = 0 → d.sol x = V x :=
    fun x hx => (d.trace x hx).trans ((sol.trace_of_development e trace x hx).symm.trans
      (e.trace x hx))
  have le := he (change_trace d back)
  exact ⟨Subset.antisymm le.1 (hd (sol.on_trace e trace)).1,le.2.symm⟩

def weakUnion (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E) (J : Init E) : Set (Space 2) :=
  {p | ∃ V : Space 2 → E, (∀ᵐ z ∂volume, V (spatial 2 z) = f (z 0) + J [] z) ∧
    ∃ d : Development (physicalProblem A D B Ω V), p ∈ d.dom}

theorem Solution.union_eq (sol : Solution A D f J K R U) :
    unionDom (physicalProblem A D B Ω U) = weakUnion A D B Ω f J := by
  ext p
  constructor
  · rintro ⟨d,hp⟩
    exact ⟨U,sol.trace,d,hp⟩
  · rintro ⟨V,trace,d,hp⟩
    exact ⟨sol.on_trace d trace,hp⟩

/-- One greatest development compares simultaneously with all
developments of every representative of the same weak datum. -/
def WeakMaximalBoundary (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E) (J : Init E)
    {U : Space 2 → E} {R : Y 2 → ℝ} (Z : Chart U R) : Prop :=
  ∃ d : Development (physicalProblem A D B Ω U), Greatest d ∧
    d.dom = weakUnion A D B Ω f J ∧
    below R ⊆ d.dom ∧ EqOn d.sol U (below R) ∧
    frontier d.dom ∩ roof R = range Z.contact ∧
    ∀ V : Space 2 → E, (∀ᵐ z ∂volume, V (spatial 2 z) = f (z 0) + J [] z) →
      ∀ e : Development (physicalProblem A D B Ω V),
        e.dom ⊆ d.dom ∧ EqOn d.sol e.sol e.dom ∧ EqOn U e.sol (below R ∩ e.dom)

theorem MaximalBoundary.representative (h : MaximalBoundary A D B Ω Z)
    (sol : Solution A D f J K R U) : WeakMaximalBoundary A D B Ω f J Z := by
  obtain ⟨common,d,greatest,domain,sub,agree,edge⟩ := h
  refine ⟨d,greatest,domain.trans sol.union_eq,sub,agree,edge,?_⟩
  intro V trace e
  let q := sol.on_trace e trace
  exact ⟨(greatest q).1,(greatest q).2,common q⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.Solution.trace_of_development
#print axioms Cusp.FullClock.Solution.same_greatest
#print axioms Cusp.FullClock.Solution.union_eq
#print axioms Cusp.FullClock.MaximalBoundary.representative
