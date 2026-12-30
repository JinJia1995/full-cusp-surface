import MHDFourCusp.GeneralEntranceBall

/-!
# Uniform pressure entrances for compact families of plane data and a genuine open ball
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

theorem entrance_ball_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ m : ℕ, 1 ≤ m →
    ∃ B > (0:ℝ), ∃ J > (1:ℝ), ∃ w > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ σ ∈ Ioo (0:ℝ) (pressureWidth J r), ∀ N q : ℕ, 6 ≤ N → 55 ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ), ∃ p P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U T V, ∃ z : Family → State,
      PlaneResult (b i) (φ i) ε ρ d (timingData (hb i) (hm i)) t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      Gate d (b i) ε w r σ B J t y x (timingData (hb i) (hm i)) R U z m (N-4) q ∧
      EntranceBall d w r σ B J t y x (timingData (hb i) (hm i)) R U z
        m N q ε F p P (b i) (φ i) ρ G V := by
  obtain ⟨d,ρ₀,hρ₀,start⟩ := inlet_family hb hc hm hf hs
  refine ⟨d,ρ₀,hρ₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,J,hJ,w,hw,make⟩ := start m hm'
  refine ⟨B,hB,J,hJ,w,hw,?_⟩
  filter_upwards [make,Ioo_mem_nhdsGT zero_lt_one] with r run hr
  intro σ hσ N q hN hq
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,result⟩ := run N q hN (by omega)
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,δ,hδ,solve⟩ := result ρ hρ
  obtain ⟨δ',hδ',hit⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 δ from Ioo_mem_nhdsGT hδ).and
      (accurate B hJ hσ.1 hq))
  refine ⟨safe,δ',hδ',?_⟩
  intro ε hε i
  obtain ⟨t,y,x,l,R,G,U,T,V,z,plane,ref,hl,charts,ball⟩ := solve ε (hit hε).1 i
  have gate : Gate d (b i) ε w r σ B J t y x (timingData (hb i) (hm i)) R U z m (N-4) q :=
    ⟨charts,hσ,hr.2.le,(hit hε).2,by omega⟩
  exact ⟨t,y,x,l,R,G,U,T,V,z,plane,ref,hl,gate,gate.ball plane ref ball⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.entrance_ball_family
