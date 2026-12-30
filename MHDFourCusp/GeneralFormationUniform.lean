import MHDFourCusp.GeneralFormationBall

/-!
# A common roof and exact boundary over a compact family of compatible balls
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile)
open scoped ContDiff

open Comparison (RoofBall)

/-- Existence and the roof require no order on the four times.
Strict comparisons are uniform for pairs with the prescribed gap. -/
theorem roof_uniform {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}
    (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    let d₀ := fun i => timingData (hb i) (hm i)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, 27 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∀ γ > (0:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U,
          PlaneResult (b i) (φ i) ε ρ d (d₀ i) t y x l R G U ∧
          RoofBall d (d₀ i) t x N P (b i) ε ρ (φ i)
            (fun j k => EarlierBy (d₀ i j) (d₀ i k) γ) := by
  intro d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,q₀,hN₀,_,run⟩ :=
    Comparison.witness_family hb hc hm hf hs (le_refl 23)
  have cont := timing_continuous hb hc hs hm hf
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨_,_,_,_,_,_,_,_,P,hP,get⟩ := run N hN q₀ le_rfl
  refine ⟨P,hP,?_⟩
  intro ρ hρ γ hg
  have live := (get ρ hρ).2 (fun _ _ _ _ => True)
    (fun _ _ _ _ => Eventually.of_forall fun _ => trivial)
  have ord := order_uniform d₀ (fun i => (cont i).1) (fun i => (cont i).2.2.1) (2*d.C+3) hg
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((live.and ord).and (Comparison.small_displacements d))
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he i
  obtain ⟨⟨sol,order⟩,small⟩ := choose he
  obtain ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,_,_,ball⟩ := sol i
  have speed (j) : |(d₀ i j).c| ≤ 2 := (abs_c j (hb i)).le.trans (by norm_num)
  exact ⟨t,y,x,l,R,G,U,plane,ball.roof_result plane ⟨he.1,ref.amplitude.2.le⟩
    small speed (fun j k lt => order j k i lt)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.roof_uniform
