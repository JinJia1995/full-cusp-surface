import FullCuspMaximal
import FullCuspPastCompletion
import FullCuspFirstSlice
import FullCuspMass
import FullCuspSimple
import FullCuspIncoming
import FullCuspJoint
import FullCuspRepresentative

/-!
# Formation, asymptotics and the domain of the same solution

The initial perturbation is chosen last. Even the time collar and
the error constant in the scaled differential are uniform over all
the perturbations. No spectral information is postulated away from
the central state. The eigenpair at every contact is identified with
one fixed continuation of the simple eigenpair there.
-/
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

open Chain TerminalUpgrade

/-- The variable clock and the original first singular slice
are both tested with the physical spatial gradient. -/
def FirstSlice {U : Space 2 → E} {R : Y 2 → ℝ} (Z : Chart U R) : Prop :=
  ∀ t₀, IsLeast (range R) t₀ → ∀ x y,
    PhysicalGradientSingular (time 2) (spatialGradSize U) t₀ (event t₀ x y) ↔
      R y = t₀ ∧ x = Z.location y

/-- One collection of constants for all scaled observation windows.
Only the length of the window is allowed to vary. -/
structure Windows where
  collar : ℝ → ℝ
  error : ℝ → ℝ
  positive : ∀ L, 0 < L → 0 < collar L ∧ 0 < error L

theorem FrameData.windows (b : FrameData g N center radius τ)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) (hC : 0 < C) :
    ∃ w : Windows, ∀ {J : Init E} {K ν : ℝ} (s : Foliation b J K ν C),
      ∀ L, 0 < L → s.Gradient hτ hT tight L (w.collar L) (w.error L) := by
  have bound (L : ℝ) := b.gradient_uniform hτ hT tight hC (max L 1)
    (one_pos.trans_le (le_max_right _ _))
  choose α F ok using bound
  refine ⟨⟨α,F,fun L _ => ⟨(ok L).1,(ok L).2.1⟩⟩,?_⟩
  intro J K ν s L _ y t ht ζ hζ
  exact (ok L).2.2 s y t ht ζ (hζ.trans (le_max_left _ _))

/-- The graph, the solution and the upper surface are all obtained
from the single covered family s. The three components of the graph
are Φ, U and J. The selected family R returns the vector and speed. -/
structure Surface (s : Foliation b J K (8*ν) C) (c : Constants) (W : Set E)
    (R : E × Y 2 → E × ℝ) (ρ : ℝ) (window : Windows)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) : Prop where
  estimates : Complete s c W
  first : FirstSlice (chart s.covered)
  base : s.k.b = baseTime w x₀ τ
  inverse : (s.geometry hτ hT tight).Incoming s.covered
  continuousTrace : (s.geometry hτ hT tight).Joint s.covered
  minimum : (s.geometry hτ hT tight).MassExpansion s.covered
    (K + (g.win.M+g.win.m/2)/2 * (C/(g.win.m/2))^2)
  family : ∀ y, s.SimpleAt R ρ y
  profile : ∀ L, 0 < L → s.Gradient hτ hT tight L (window.collar L) (window.error L)
  maximal : MaximalBoundary A D B Ω (chart s.covered)
  weak : WeakMaximalBoundary A D B Ω f J (chart s.covered)

/-- All existential quantities, including the clocks, are constructed
from the symmetric system, the plane profile and the perturbation. -/
def CompleteCusp (A : E → E →L[ℝ] E) (D : Fin 2 → E → E →L[ℝ] E)
    (B : E → LocalEnergy.Form E) (Ω : Set E) (f : ℝ → E) (w : ℝ → ℝ) (x₀ : ℝ)
    (ℓ : E →L[ℝ] ℝ) : Prop :=
  ∃ (g : Setup A D B Ω f w x₀ ℓ) (σ : ℝ), 0 < σ ∧
    ∃ ht : σ < Plane.T w x₀, ∃ shape : σ ≤ g.shapeTol,
    ∀ τ : ℝ, ∀ hτ : 0 < τ, ∀ short : τ ≤ σ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
    ∃ (b : FrameData g N center radius τ) (W : Set E) (K ν C η : ℝ)
      (c : Constants) (R : E × Y 2 → E × ℝ) (ρ : ℝ) (window : Windows),
      Uniform b W K ν C η ∧ Selected A D ℓ f w x₀ R ρ ∧
      ∀ J : Init E, WeakPerturbation N per center radius J → size N center radius J ≤ η →
        ∃ s : Foliation b J K (8*ν) C,
          Surface s c W R ρ window hτ (short.trans_lt ht) (short.trans shape)

end
end Cusp.FullClock

namespace Cusp.Branch
open Set FullClock FullAtlas FullAtlas.Cuts FullBoundary SimpleWave Cartesian
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}

set_option maxHeartbeats 900000 in
theorem Symmetric.complete_cusp_with_amplitude (sys : Symmetric A D B Ω)
    (prof : Profile A f w x₀ Ω) (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    CompleteCusp A D B Ω f w x₀ ℓ := by
  obtain ⟨g,σ,hσ,ht,shape,run⟩ := complete_with_amplitude sys prof ℓ unit
  refine ⟨g,σ,hσ,ht,shape,?_⟩
  intro τ hτ short
  have hT := short.trans_lt ht
  have tight := short.trans shape
  obtain ⟨N₀,order⟩ := run τ hτ short
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨b,W,K,ν,C,e,c,unif,start⟩ := order N hN center radius
  obtain ⟨R,ρ,e',sel,positive,family⟩ := b.simple_uniform sys prof unit hτ hT tight
  obtain ⟨window,bound⟩ := b.windows hτ hT tight unif.chart
  have h : Uniform b W K ν C (min e e') :=
    {unif with threshold := lt_min unif.threshold positive}
  refine ⟨b,W,K,ν,C,min e e',c,R,ρ,window,h,sel,?_⟩
  intro J orig norm
  obtain ⟨low₁,low₂⟩ := le_min_iff.mp norm
  obtain ⟨s,est⟩ := start J orig low₁
  let G := s.geometry hτ hT tight
  have early := est.detailed.formation
  have full := est.maximal sys prof h
  exact ⟨s,est,fun _ t => early.first_slice t,s.matchData.base,G.incoming s.covered,G.joint s.covered,
    s.mass_expansion hτ hT h.derivative G,family s orig low₂,bound s,full,
    full.representative early.solution⟩

/-- Main theorem in three space dimensions. There is no input about
a solution, a causal domain, a cover or a singular set. -/
theorem Symmetric.strong_order_native3_complete_cusp
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω) :
    ∃ ℓ : E →L[ℝ] ℝ, ℓ (deriv f x₀) = 1 ∧ CompleteCusp A D B Ω f w x₀ ℓ := by
  obtain ⟨ℓ,unit⟩ := functional prof.tangent
  exact ⟨ℓ,unit,sys.complete_cusp_with_amplitude prof ℓ unit⟩

end
end Cusp.Branch

#print axioms Cusp.Branch.Symmetric.complete_cusp_with_amplitude
#print axioms Cusp.Branch.Symmetric.strong_order_native3_complete_cusp
