import FullCuspSharp
import FullCuspIntrinsicBoundary
import FullCuspPastLower
import FullCuspDistanceReal
import FullCuspEnclosure

/-!
# The maximal development for the physical cone

The comparison below uses the entire open state space. The compact
neighborhood and the constant speed in the construction of the
one-sided extensions do not restrict competing developments.
-/

namespace Cusp.FullBoundary
open Set Cartesian FullAtlas
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {P : Problem n E} {M : E → LocalEnergy.Form E}

/-- Comparison and gluing for any initial slice and any number
of transverse variables. All characteristic families enter the cone. -/
theorem compatible_intrinsic (sys : Branch.Symmetric P.A P.D M P.Ω)
    (H : ∀ v ∈ P.Ω, P.B v = propagation P M v) : Compatible P := by
  apply physical_overlap sys (fun v hv => (H v hv).symm.subset)
    (intrinsic_continuity sys H)
  intro d f p hp common
  have cp := past_compact (intrinsic_regular sys H) d p hp
  obtain ⟨a⟩ := distance_exists sys H d p hp cp
  exact a.tube hp cp common

end
end Cusp.FullBoundary

namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}
open FullAtlas FullRestart Branch
open scoped ContDiff

variable {K ν C : ℝ} {W : Set E}


/-- Only the values of U on the initial slice enter this problem. -/
def physicalProblem (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (U : Space 2 → E) : Problem 2 E :=
  {problem A D Ω U with B := propagation (problem A D Ω U) B}

/-- All comparisons concern the original Cauchy problem on Ω.
The greatest solution agrees with the incoming field, and every
competitor agrees with it on the common part of their domains. -/
def MaximalBoundary (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E)
    {U : Space 2 → E} {R : Y 2 → ℝ} (Z : Chart U R) : Prop :=
  let P := physicalProblem A D B Ω U
  (∀ f : Development P, EqOn U f.sol (below R ∩ f.dom)) ∧
  ∃ d : Development P, Greatest d ∧ d.dom = unionDom P ∧
    below R ⊆ d.dom ∧ EqOn d.sol U (below R) ∧
    frontier d.dom ∩ roof R = range Z.contact

variable [FiniteDimensional ℝ E]

theorem Complete.maximal {η : ℝ} {c : Constants} {s : Foliation b J K (8*ν) C}
    (h : Complete s c W) (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (constraints : Uniform b W K ν C η) :
    MaximalBoundary A D B Ω (chart s.covered) := by
  letI : Nontrivial E := ⟨deriv f x₀,0,prof.tangent⟩
  let P := physicalProblem A D B Ω (field s.covered)
  have H : ∀ v ∈ P.Ω, P.B v = propagation P B v := fun _ _ => rfl
  have compat : Compatible P := compatible_intrinsic sys H
  obtain ⟨d,_,_,sub,agree,boundary⟩ := h.boundary
  obtain ⟨D₀,greatest,union,inc,eq,exact_boundary⟩ :=
    intrinsic_of_fixed_boundary sys H compat constraints.inside constraints.speed
      constraints.flux h.detailed.formation.solution.positive (chart s.covered)
      d sub agree boundary
  refine ⟨?_,D₀,greatest,union,inc,eq,exact_boundary⟩
  intro other p hp
  exact (eq hp.1).symm.trans ((greatest other).2 hp.2)

end
end Cusp.FullClock

#print axioms Cusp.FullBoundary.compatible_intrinsic
#print axioms Cusp.FullClock.Complete.maximal
