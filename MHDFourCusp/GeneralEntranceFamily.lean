import MHDFourCusp.GeneralEntranceQuadratic

/-!
# Four common pressure charts and the open ball of three-dimensional solutions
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

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
  {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}

theorem inlet_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ m : ℕ, 1 ≤ m →
    ∃ B > (0:ℝ), ∃ J > (1:ℝ), ∃ w > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ N q : ℕ, 6 ≤ N → 2 ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ), ∃ p P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U T V, ∃ z : Family → State,
      PlaneResult (b i) (φ i) ε ρ d (timingData (hb i) (hm i)) t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      (∀ j, Inlet d j (b i) ε w r B J (t j) (y j) (x j)
        (timingData (hb i) (hm i) j) R U (z j) m) ∧
      MixedBall N q ε F p P (b i) (φ i) ρ G V := by
  obtain ⟨d,ρ₀,pos,get⟩ := mixed_ball_family hb hc hm hf hs
  have support : ∀ i y, d.D < |y| → φ i y = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := get 6 2 (by decide) le_rfl
    obtain ⟨_,δ,hδ,result⟩ := run ρ₀ ⟨pos,le_rfl⟩
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,sol,_⟩ := result _ ⟨half_pos hδ,half_lt_self hδ⟩ i
    exact sol.support
  refine ⟨d,ρ₀,pos,?_⟩
  intro m hm'
  obtain ⟨B,hB,J,hJ,w,hw,choose⟩ := inlets hb hc support hm hf m hm'
  refine ⟨B,hB,J,hJ,w,hw,?_⟩
  filter_upwards [choose] with r pressure
  intro N q hN hq
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,run⟩ := get N q hN hq
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,δ,hδ,result⟩ := run ρ hρ
  obtain ⟨e,he,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ).and pressure)
  refine ⟨safe,e,he,?_⟩
  intro ε hε i
  obtain ⟨t,y,x,l,R,G,U,T,V,sol,ref,hl,ball⟩ := result ε (small hε).1 i
  choose z inlet using (small hε).2 i sol
  exact ⟨t,y,x,l,R,G,U,T,V,z,sol,ref,hl,inlet,ball⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.inlet_family
