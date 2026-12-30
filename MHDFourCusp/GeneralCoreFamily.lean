import MHDFourCusp.GeneralCapFamily
import MHDFourCusp.GeneralCoreBall

/-!
# A uniform first slice over compact profile families at any larger precision
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open CartesianEnergy
open scoped ContDiff
open Cusp.FullBoundary
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

open PressureWord.Top.Joint.EntryEnergy (FamilyBounds)
open PressureWord.Top.Joint.Fiber (PencilBounds)
variable {m : ℕ}

theorem slice_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) (hm₀ : 23 ≤ m) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ q₀ : ℕ, m+4 ≤ N₀ ∧ 717 ≤ q₀ ∧
    ∀ N ≥ N₀, ∀ q ≥ q₀, ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ),
    ∃ p P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∀ W : Family → PencilBounds → ℝ → ℝ → Prop,
    (∀ i u r, 0 < r → ∀ᶠ ε in 𝓝[>] (0:ℝ), W i u r ε) →
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∃ t y x l R G U T V, ∃ v₀ : FamilyBounds (b i),
      let d₀ := timingData (hb i) (hm i)
      PlaneResult (b i) (φ i) ε ρ d d₀ t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ 2*ε^50 < l ∧
      (∀ j, W j (v₀.data j) (v₀.r j) ε) ∧
      SliceWitnessBall v₀ t x l m N q ε F p P (φ i) ρ d.W G V := by

  obtain ⟨d,ρ₀,pos,N₀,q₀,h₁,h₂,go⟩ := witness_family hb hc hm hf hs hm₀
  refine ⟨d,ρ₀,pos,N₀,q₀,h₁,h₂,?_⟩
  intro N hN q hq
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,get⟩ := go N hN q hq
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,all⟩ := get ρ hρ
  refine ⟨safe,?_⟩
  intro W ev
  let Z := fun i b r ε => W i b r ε ∧ NearReady i b ρ d.W ε
  have cost (i b r) (hr : 0 < r) : ∀ᶠ ε in 𝓝[>] (0:ℝ), Z i b r ε :=
    (ev i b r hr).and (near_ready i b hρ.1 d.positive.2.2.1)
  have live := all Z cost
  have support (i) : ∀ y, d.D < |y| → φ i y = 0 := by
    obtain ⟨_,sample⟩ := live.exists
    obtain ⟨_,_,_,_,_,_,_,_,_,_,plane,_⟩ := sample i
    exact plane.support
  obtain ⟨A,hA,away⟩ := away_reference hb hc hm hf d support 18
  filter_upwards [live,away,exterior_ready hρ.1 safe H A] with ε certificates far ready
  intro i
  obtain ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,floor,fees,ball⟩ := certificates i
  have bounds : AwayBounds ε A x G V := fun z hz out k hk =>
    far i ρ t y x l R G U plane T V ref.regular z (ref.present z hz) hz out k (by omega)
  have hl : ε^50 < l := by linarith only [floor,pow_pos ref.amplitude.1 50]
  exact ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,floor,fun j => (fees j).1,
    ball.first_slice plane ref (ready _ (hb i)) (fun j => (fees j).2) hA.le bounds hl (by omega)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.slice_family
