import MHDFourCusp.GeneralArrival

/-!
# The full compact family reaches the regular entrance at polynomial precision
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
open Cusp.FullBoundary
def Stable (N q : ℕ) (ε F : ℝ) (p P : ℕ) (β : ℝ) (φ : ℝ → State)
    (ρ : ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) : Prop :=
  ∀ ξ : Space → State, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∀ S : Set State, IsOpen S → S ⊆ Ω → Metric.ball (background β) ρ ⊆ S →
      ∃ v : Development (Cauchy.problem S (cauchyDatum β φ ε ξ)),
        Arrival N q ε F p β φ ξ (ρ/2) G U v

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

theorem arrival_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ N q : ℕ, 6 ≤ N → 2 ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ), ∃ p P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U T V,
      PlaneResult (b i) (φ i) ε ρ d (timingData (hb i) (hm i)) t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      Stable N q ε F p P (b i) (φ i) ρ G V := by
  obtain ⟨d,r,hr,make⟩ := reference_family hb hc hm hf hs
  obtain ⟨δ,hδ,safe⟩ := Slab.safe_exists
  refine ⟨d,min r δ,lt_min hr hδ,?_⟩
  intro N q hN hq
  obtain ⟨M,hM,H,hH,n,build⟩ := make N
  obtain ⟨F,p,P,hF,hP,est⟩ := uniform_data hN hq d hM hH
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  have good := safe.shrink (hρ.2.trans (min_le_right _ _))
  obtain ⟨e,he,sol⟩ := build ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have sm := nearby_uniform (half_pos hρ.1) (H+8)
  have lower := d.positive.2.1
  obtain ⟨e',he',ok⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 (min e d.s) from
      Ioo_mem_nhdsGT (lt_min he lower)).and sm).and est)
  refine ⟨good,e',he',?_⟩
  intro ε hε i
  obtain ⟨⟨⟨hp,hi⟩,_,hu,hsmall⟩,cmp⟩ := ok hε
  obtain ⟨t,y,x,l,R,G,U,T,V,v,ref⟩ := sol ε ⟨hp,hi.trans_le (min_le_left _ _)⟩ i
  obtain ⟨j,hj⟩ := v.envelope.minimum.2
  have hl : ε^50 < l := (pow_le_of_le_one hp.le hu (by decide : 50 ≠ 0)).trans_lt
    ((hi.trans_le (min_le_right _ _)).trans ((v.range j).1.trans_eq hj.symm))
  have hq' := pow_le_pow_of_le_one hp.le hu hq
  have hP' := pow_le_of_le_one hp.le hu hP.ne'
  have h₁ : ε^q/2+H*ε ≤ ρ/2 := by linarith only [hsmall,hq',hp,sq_nonneg ε]
  have h₂ : 8*ε^P+H*ε ≤ ρ/2 := by linarith only [hsmall,hP',sq_nonneg ε]
  have cost : FromData N q ε F p P (b i) (φ i) G V := cmp (hb i) (fun z => (v.envelope.graph.bounds z).2) ref
  refine ⟨t,y,x,l,R,G,U,T,V,v,ref,hl,?_⟩
  intro ξ loc small div S hS hΩ incl
  exact arrival hN (hb i) (hm i).profile v.envelope hl good (half_lt_self hρ.1)
    h₁ h₂ ref cost loc small div hS hΩ incl

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.arrival_family
