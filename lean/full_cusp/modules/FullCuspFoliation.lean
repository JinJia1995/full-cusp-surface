import FullCuspInputs

/-!
# From the initial perturbation to a covered family

All auxiliaries in this file are constructed. In particular no covering,
choice of contact points or extension past first contact is assumed.
-/
namespace Cusp.FullClock
open Set Cartesian Filter FullCover FullCurrent FullAtlas.Cuts FullBoundary SimpleWave
open scoped Real Topology
noncomputable section

variable {δ : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : E → E →L[ℝ] E} {D : Fin 2 → E → E →L[ℝ] E}
  {B : E → LocalEnergy.Form E} {Ω : Set E} {f : ℝ → E} {w : ℝ → ℝ} {x₀ : ℝ}
  {ℓ : E →L[ℝ] ℝ}
  {g : Setup A D B Ω f w x₀ ℓ} {N : ℕ} {center radius τ : ℝ}
  {b : FrameData g N center radius τ} {J : Init E} {i : Parameter δ}

open FullMixed FullAtlas Chain Branch FullSine

/-- The quantities K, ν and C are fixed before the datum. -/
structure Foliation (b : FrameData g N center radius τ) (J : Init E) (K ν C : ℝ) where
  δ : ℝ
  positive : 0 < δ
  narrow : 160*Plane.T w x₀*δ ≤ τ
  shallow : tilt w x₀ δ*ν < 1
  c : ∀ i : Parameter δ, Cut b J i
  m : ∀ i, (c i).graph.Graph
  small : ∀ i : Parameter δ, b.ξ J i ≤ min τ 1
  k : Cuts (Parameter δ) 2 E
  matchData : Matches b c m k.toSeparate
  chartBound : k.C = C
  fields : Assembly.OnCuts (problem A D Ω (c (flat positive)).U)
    b.K (tilt w x₀ δ) k.toSeparate
  jbound : Jet k (fun i => (c i).Jphys (m i)) 12 K
  pbound : Jet k (fun i => (c i).Pphys (m i)) 12 K
  covered : k.Covered

variable [FiniteDimensional ℝ E]

def Admits (b : FrameData g N center radius τ) (K ν C η : ℝ) : Prop :=
  0 < K ∧ 1 ≤ ν ∧ 0 < C ∧ 0 < η ∧ SpeedBound (problem A D Ω 0) B b.K ν ∧
    ∀ J : Init E, WeakPerturbation N per center radius J →
      size N center radius J ≤ η → Nonempty (Foliation b J K ν C)

set_option maxHeartbeats 1200000 in
theorem FrameData.at_speed (b : FrameData g N center radius τ) (prod : Produces b)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol)
    (ν : ℝ) :
    ∃ K C η : ℝ, 0 < K ∧ 0 < C ∧ 0 < η ∧ ∀ J : Init E,
      WeakPerturbation N per center radius J → size N center radius J ≤ η →
      Nonempty (Foliation b J K ν C) := by
  obtain ⟨μ,_,agree⟩ := Overlap.comparison sys b.compact b.inside
  obtain ⟨K,hK,pair⟩ := b.pair_bound hτ hT
  obtain ⟨C,hC,bridge⟩ := b.bridge_uniform sys prof hτ hT tight
  obtain ⟨η,hη,run⟩ := b.select prod hτ hT hK (max μ ν)
  refine ⟨K,C,η,hK,hC,hη,?_⟩
  intro J orig norm
  obtain ⟨s⟩ := run J orig norm
  obtain ⟨H,M,ch⟩ := bridge s.budget.time s.small s.c s.m
  have data := M.onCuts hτ hT s.budget.time s.positive s.angular s.sync s.entrance
  obtain ⟨overlap,causal⟩ := s.slope (hτ.trans hT)
  let k : Cuts (Parameter s.δ) 2 E := Assembly.synchronize agree overlap data
  have matchK : Matches b s.c s.m k.toSeparate := M
  let G := mkGeometry hτ hT s.budget.time tight s.small s.c s.m k M.rad M.base M.top M.pos
  obtain ⟨js,ps⟩ := pair matchK s.budget.time
  have tests := spacing_test matchK hτ hT s.budget.time s.positive orig G hK js
  have all := coverage s.positive matchK hτ hT s.budget.time tight s.small orig
    (reserve G) hK (mul_nonneg b.pos.le g.ref.positive.le) s.budget tests
    (fun i => (s.c i).Jphys_periodic (s.m i))
  exact ⟨⟨s.δ,s.positive,s.budget.time,causal,s.c,s.m,s.small,
    k,matchK,ch,data,js,ps,all⟩⟩
theorem FrameData.foliation (b : FrameData g N center radius τ) (prod : Produces b)
    (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (hτ : 0 < τ) (hT : τ < Plane.T w x₀) (tight : τ ≤ g.shapeTol) :
    ∃ K ν C η : ℝ, Admits b K ν C η := by
  obtain ⟨_,ν,_,hn,_,speed⟩ := b.speeds sys
  obtain ⟨K,C,η,hK,hC,hη,start⟩ := b.at_speed prod sys prof hτ hT tight ν
  exact ⟨K,ν,C,η,hK,hn,hC,hη,speed,start⟩

/-- No existence theorem for the cut problems is an input to this result. -/
theorem full_family (sys : Symmetric A D B Ω) (prof : Profile A f w x₀ Ω)
    (ℓ : E →L[ℝ] ℝ) (unit : ℓ (deriv f x₀) = 1) :
    ∃ (g : Setup A D B Ω f w x₀ ℓ) (σ : ℝ), 0 < σ ∧ σ < Plane.T w x₀ ∧
    σ ≤ g.shapeTol ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ center radius : ℝ,
      ∃ (b : FrameData g N center radius τ) (K ν C η : ℝ), Admits b K ν C η := by
  obtain ⟨g,σ,hσ,ht,run⟩ := construct sys prof ℓ unit
  refine ⟨g,min σ g.shapeTol,lt_min hσ g.shapeTol_pos,
    (min_le_left _ _).trans_lt ht,min_le_right _ _,?_⟩
  intro τ hτ small
  obtain ⟨short,tight⟩ := le_min_iff.mp small
  obtain ⟨N₀,solve⟩ := run τ hτ short
  refine ⟨N₀,?_⟩
  intro N hN center radius
  obtain ⟨b,prod⟩ := solve N hN center radius
  exact ⟨b,b.foliation prod sys prof hτ (short.trans_lt ht) tight⟩

end
end Cusp.FullClock

#print axioms Cusp.FullClock.FrameData.foliation
#print axioms Cusp.FullClock.full_family
