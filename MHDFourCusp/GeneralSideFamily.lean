import MHDFourCusp.GeneralSideWidth
import MHDFourCusp.GeneralEntrancePair

/-!
# Simultaneous smooth contacts above every datum of a compatible Sobolev ball
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open CartesianEnergy
open scoped ContDiff
open Cusp.FullBoundary
variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

open General.Entry.Sample (Atlas atlas_exists Levels)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds Measurements Realizes uniform_costs)
open PressureWord.Top.Joint.Fiber (PencilBounds)
variable {d : PlaneBounds} {B J B₁ J₁ w₁ P₀ ρ σ : ℝ}
  {s : Atlas d B₁ J₁ P₀} {m N k M q : ℕ}

/-- Each site fee can be fixed before taking a common amplitude threshold.
The high order and the exponent of the error can both be increased. -/
theorem measured_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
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
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      (∀ j, W j (v₀.data j) (v₀.r j) ε) ∧
      MeasuredBall v₀ t x m N q ε F p P (φ i) ρ G V := by
  obtain ⟨d,ρ₀,pos,low⟩ := paired_ball_family hb hc hm hf hs
  obtain ⟨B₁,hB₁,J₁,hJ₁,w₁,_,high⟩ := low 13 14 717 (by decide) (by decide) (by decide)
  obtain ⟨P₀,⟨s⟩⟩ := atlas_exists d hB₁ hJ₁
  obtain ⟨L,levels⟩ := s.levels hm₀
  have nested := levels.nested
  obtain ⟨B,_,J,hJ,w,_,get⟩ := high (2*L+7) (by omega)
  obtain ⟨r,σ,hσ,go⟩ := pick_width hJ hJ₁ get
  let k := 2*L+8
  refine ⟨d,ρ₀,pos,k+4,51*k+3,by omega,by omega,?_⟩
  intro N hN q hq
  have floor : 717 ≤ q := by omega
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,run⟩ := go N q (by omega) floor
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,ev⟩ := run ρ hρ
  refine ⟨safe,?_⟩
  intro W tests
  obtain ⟨δ,room,ready⟩ := measure_at levels B hJ hρ.1 safe hσ (le_refl k)
    (le_refl (2*L+7)) hq tests
  filter_upwards [ev,ready] with ε results fees
  intro i
  obtain ⟨t,y,x,l,R,G,U,T,V,z,plane,ref,hl,gate,_,ball⟩ := results i
  obtain ⟨v₀,price,paid⟩ := fees _ (hb i)
  exact ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,hl,price,
    ball.measure gate plane (by omega) hN floor paid room⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.measured_family
