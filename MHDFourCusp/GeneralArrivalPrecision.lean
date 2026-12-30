import MHDFourCusp.GeneralArrivalSequence

/-!
# Compact families with arbitrary prescribed mixed accuracy up to the entrance buffer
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

theorem mixed_ball_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ N q : ℕ, 6 ≤ N → 2 ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ), ∃ p P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U T V,
      PlaneResult (b i) (φ i) ε ρ d (timingData (hb i) (hm i)) t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      MixedBall N q ε F p P (b i) (φ i) ρ G V := by
  obtain ⟨d,r,hr,make⟩ := arrival_family hb hc hm hf hs
  obtain ⟨w,hw,hk,hv,hz,cover⟩ := convex_tube
  let K := Metric.cthickening w (background '' fields)
  have ho : K ⊆ Ω := fun _ hu => (hz hu).1.1
  refine ⟨d,min r w,lt_min hr hw,?_⟩
  intro N q hN hq
  obtain ⟨M,hM,L,hL,n,F,hF,p,P,hP,get⟩ := make N (mixedExponent N q) hN
    (by unfold mixedExponent; omega)
  have close : ∀ᶠ ε in 𝓝[>] (0:ℝ), ErrorBound N q K L ε :=
    Mixed.precise (N-4) q hL.le hk hv ho
  refine ⟨M,hM,L,hL,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,δ,hδ,sol⟩ := get ρ ⟨hρ.1,hρ.2.trans (min_le_left _ _)⟩
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), L*ε < ρ/2 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using half_pos hρ.1)
  obtain ⟨e,he,hit⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ).and close).and
      (small.filter_mono nhdsWithin_le_nhds))
  refine ⟨safe,e,he,?_⟩
  intro ε hε i
  obtain ⟨⟨hδ',bound⟩,low⟩ := hit hε
  obtain ⟨t,y,x,l,R,G,U,T,V,v,ref,hl,st⟩ := sol ε hδ' i
  have sub := (Metric.closedBall_subset_closedBall
    ((half_lt_self hρ.1).le.trans (hρ.2.trans (min_le_right _ _)))).trans (cover _ (hb i))
  exact ⟨t,y,x,l,R,G,U,T,V,v,ref,hl,st.mixed_ball ref hL.le (by omega)
    (hb i) (hm i).profile v.envelope hl hρ.1 safe sub low.le bound⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.mixed_ball_family
