import MHDFourCusp.GeneralIncomingFamily
import MHDFourCusp.GeneralIncomingBall
import MHDFourCusp.GeneralFormationFirstUniform

/-!
# Four-cusp formation on compact families of admissible MHD data
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile)
open scoped ContDiff

open Comparison (FormationBall IncomingBounds)
open PressureWord.Top.Joint.Fiber (PencilBounds)

/-- Compact families with bounded common support. The derivative order is arbitrary.
The exponent and the finite set of incoming constants are independent of the gap γ.
The strict order conclusion only uses comparisons with the given positive gap. -/
theorem formation_uniform (m : ℕ) {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b : I → ℝ} {φ : I → ℝ → State} {a τ : I → Family → ℝ} {D : ℝ}
    (hb : ∀ i, b i ∈ fields) (hc : Continuous b)
    (hm : ∀ i, InitialTest (background (b i)) (φ i) (a i) (τ i))
    (hf : ∀ n, Continuous (jet (fun i => (hm i).profile) n))
    (hs : ∀ i y, D < |y| → φ i y = 0) :
    let d₀ := fun i => timingData (hb i) (hm i)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀,
        ∃ C : Set (PencilBounds × IncomingBounds), C.Finite ∧ ∀ γ > (0:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ i, ∃ t y x l R G U,
          PlaneResult (b i) (φ i) ε ρ d (d₀ i) t y x l R G U ∧
          FormationBall C (max m 16) d (d₀ i) t x l N P (b i) ε ρ (φ i)
            (fun j k => EarlierBy (d₀ i j) (d₀ i k) γ) := by
  intro d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,q₀,hN₀,_,run⟩ :=
    Comparison.incoming_family hb hc hm hf hs (le_max_right m 16)
  have cont := timing_continuous hb hc hs hm hf
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨_,_,_,_,_,_,_,_,P,hP,get⟩ := run N hN q₀ le_rfl
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,live⟩ := (get ρ hρ).2
  refine ⟨C,hC,?_⟩
  intro γ hg
  have ord := order_uniform d₀ (fun i => (cont i).1) (fun i => (cont i).2.2.1) (2*d.C+3) hg
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((live.and ord).and (Comparison.small_displacements d))
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he i
  obtain ⟨⟨sol,order⟩,small⟩ := choose he
  obtain ⟨t,y,x,l,R,G,U,T,V,v₀,plane,ref,_,pick,ball⟩ := sol i
  have speed (j) : |(d₀ i j).c| ≤ 2 := (abs_c j (hb i)).le.trans (by norm_num)
  exact ⟨t,y,x,l,R,G,U,plane,ball.formation (hb i) pick plane ⟨he.1,ref.amplitude.2.le⟩
    small speed (fun j k lt => order j k i lt)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.formation_uniform
