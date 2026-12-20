import FullCuspNative3
import FullCuspProfiles
import FullCuspScaled
import FullCuspScaledRank
import FullCuspSurface

/-!
# Uniform estimates and the incoming profile

The width of the physical tube, the two constants in its derivative
law and the error in the signed cube-root expansion are fixed before
the datum. The angular derivatives through order eight, including
all derivatives of the contact location, are estimated in the original
perturbation norm. The full rescaled vector profile uses the real
inverse of Z ↦ Z + B Z³.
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
open FullAtlas Branch
open scoped ContDiff

variable {K ν C : ℝ} {W : Set E}

open FullGraph

structure Constants where
  surface : ℝ
  jet : ℝ
  duration : ℝ
  radius : ℝ
  lower : ℝ
  upper : ℝ
  lip : ℝ
  remainder : ℝ
  surface_pos : 0 < surface
  jet_pos : 0 < jet
  duration_pos : 0 < duration
  radius_pos : 0 < radius
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  lip_pos : 0 < lip
  remainder_pos : 0 < remainder

/-- Additional estimates on the very same solution as in Formation.
Here c is a list of constants selected before the initial perturbation.
In particular the spacing, state and position in ClosedJets are the
three components read from the glued physical chart. -/
structure Detailed (s : Foliation b J K ν C) (c : Constants) : Prop where
  formation : Formation A D Ω f w x₀ ℓ J b.K ν c.surface (size N center radius J)
      (chart s.covered)
  top : SurfaceBound w x₀ (chart s.covered) (c.surface * size N center radius J)
  graph : ClosedJets s.covered (plane g) (g.win.r/2) (c.jet * size N center radius J)
  profiles : Profiles (chart s.covered) (g.win.r/2) c.duration c.radius
    c.lower c.upper c.lip c.remainder
  rank : ∀ y, (chart s.covered).ContactRank A D y
  scaling : ∃ G : Geometry s.k, G.r = g.win.r/2 ∧ G.a = g.ref.c/2 ∧
    G.k = g.win.m/2 ∧ G.B = 4*g.ref.c ∧ G.K = g.win.M+g.win.m/2 ∧
    G.Profile s.covered ∧ G.RankProfile s.covered A D

variable [FiniteDimensional ℝ E]

set_option maxHeartbeats 900000 in
theorem FrameData.constants (b : FrameData g N center radius τ)
    (sys : Symmetric A D B Ω) (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (hK : 0 < K) (hC : 0 < C) :
    ∃ c : Constants, ∀ {J : Init E} {ν : ℝ} (s : Foliation b J K ν C),
      1 ≤ ν → SpeedBound (problem A D Ω 0) B b.K ν →
      WeakPerturbation N per center radius J →
      size N center radius J ≤ 1 → Detailed s c := by
  obtain ⟨L,hL,top⟩ := b.surface_uniform hτ hT tight hK
  obtain ⟨Q,hQ,jet⟩ := b.graph_uniform hτ hT _ (half_pos g.ref.positive)
  obtain ⟨α,ρ,lo,hi,l,F,hα,hρ,hlo,hhi,hl,hF,profile⟩ := b.uniform_profiles hτ hT tight hC
  refine ⟨⟨L,Q,α,ρ,lo,hi,l,F,hL,hQ,hα,hρ,hlo,hhi,hl,hF⟩,?_⟩
  intro J ν s hn speed orig small
  have surface := top s orig small
  let G := s.geometry hτ hT tight
  have edge := s.matchData.margin G rfl hτ hT s.narrow tight s.small
  obtain ⟨D₀,hd,bound⟩ := s.matchData.high_bound G
  have rank := s.matchData.contact_rank sys hτ hT s.narrow s.covered
  have scale := G.scaled s.covered _ D₀ edge (margin_pos g) bound hd
  exact ⟨s.formation sys hτ hT tight orig hK hn speed surface.1,surface,
    jet s.positive s.matchData s.narrow orig G le_rfl s.covered,profile s,rank,
    G,rfl,rfl,rfl,rfl,rfl,scale,G.rank_profile s.covered scale rank⟩

end
end Cusp.FullClock
#print axioms Cusp.FullClock.FrameData.constants
