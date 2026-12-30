import MHDFourCusp.GeneralEntranceOrders

/-!
# One open perturbation ball, with the low constants chosen before the high order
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

/-- Both plane bands use the identical tip and pressure coordinate.
Only their bounds and the size of the available band may differ. -/
theorem paired_ball_family (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∀ m₁ k₁ q₁ : ℕ, 1 ≤ m₁ → 2 ≤ k₁ → 55 ≤ q₁ →
    ∃ B₁ > (0:ℝ), ∃ J₁ > (1:ℝ), ∃ w₁ > (0:ℝ), ∀ m : ℕ, 1 ≤ m →
    ∃ B > (0:ℝ), ∃ J > (1:ℝ), ∃ w > (0:ℝ), ∀ᶠ r in 𝓝[>] (0:ℝ),
    ∀ σ ∈ Ioo (0:ℝ) (min (pressureWidth J r) (pressureWidth J₁ r)),
    ∀ N q : ℕ, k₁+4 ≤ N → q₁ ≤ q →
    ∃ M > (0:ℝ), ∃ H > (0:ℝ), ∃ n : ℕ, ∃ F > (0:ℝ), ∃ p P : ℕ, 0 < P ∧
    ∀ ρ ∈ Ioc (0:ℝ) ρ₀, Slab.Safe ρ ∧
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i, ∃ t y x l R G U T V, ∃ z : Family → State,
      let d₀ := timingData (hb i) (hm i)
      PlaneResult (b i) (φ i) ε ρ d d₀ t y x l R G U ∧
      General.Reference N n (b i) (φ i) ε M H d t G T V ∧ ε^50 < l ∧
      Gate d (b i) ε w₁ r σ B₁ J₁ t y x d₀ R U z m₁ k₁ q₁ ∧
      Gate d (b i) ε w r σ B J t y x d₀ R U z m (N-4) q ∧
      EntranceBall d w r σ B J t y x d₀ R U z m N q ε F p P (b i) (φ i) ρ G V := by
  obtain ⟨d,ρ₀,pos,get⟩ := mixed_ball_family hb hc hm hf hs
  have support : ∀ i y, d.D < |y| → φ i y = 0 := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,run⟩ := get 6 2 (by decide) le_rfl
    obtain ⟨_,δ,hδ,result⟩ := run ρ₀ ⟨pos,le_rfl⟩
    intro i
    obtain ⟨_,_,_,_,_,_,_,_,_,sol,_⟩ := result _ ⟨half_pos hδ,half_lt_self hδ⟩ i
    exact sol.support
  refine ⟨d,ρ₀,pos,?_⟩
  intro m₁ k₁ q₁ hm₁ hk₁ hq₁
  obtain ⟨B₁,hB₁,J₁,hJ₁,w₁,hw₁,low⟩ := inlets hb hc support hm hf m₁ hm₁
  refine ⟨B₁,hB₁,J₁,hJ₁,w₁,hw₁,?_⟩
  intro m hm'
  obtain ⟨B,hB,J,hJ,w,hw,high⟩ := inlets hb hc support hm hf m hm'
  refine ⟨B,hB,J,hJ,w,hw,?_⟩
  filter_upwards [low,high,Ioo_mem_nhdsGT zero_lt_one] with r lo hi hr
  intro σ hσ N q hN hq
  obtain ⟨M,hM,H,hH,n,F,hF,p,P,hP,run⟩ := get N q (by omega) (by omega)
  refine ⟨M,hM,H,hH,n,F,hF,p,P,hP,?_⟩
  intro ρ hρ
  obtain ⟨safe,δ,hδ,result⟩ := run ρ hρ
  refine ⟨safe,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ,lo,hi,accurate B₁ hJ₁ hσ.1 hq₁,
    accurate B hJ hσ.1 (show 55 ≤ q by omega)] with ε hε low₀ high₀ small₁ small
  intro i
  obtain ⟨t,y,x,l,R,G,U,T,V,sol,ref,hl,ball⟩ := result ε hε i
  choose z inlet using high₀ i sol
  have gate : Gate d (b i) ε w r σ B J t y x (timingData (hb i) (hm i)) R U z m (N-4) q :=
    ⟨inlet,⟨hσ.1,(lt_min_iff.mp hσ.2).1⟩,hr.2.le,small,by omega⟩
  refine ⟨t,y,x,l,R,G,U,T,V,z,sol,ref,hl,
    ⟨?_,⟨hσ.1,(lt_min_iff.mp hσ.2).2⟩,hr.2.le,small₁,hk₁⟩,gate,gate.ball sol ref ball⟩
  intro j
  obtain ⟨z',a⟩ := low₀ i sol j
  exact (Entry.Sample.unique_tip a.tip (inlet j).tip) ▸ a

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.paired_ball_family
