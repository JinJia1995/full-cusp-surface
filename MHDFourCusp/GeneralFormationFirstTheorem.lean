import MHDFourCusp.GeneralFormationFirstUniform

/-!
# Complete first slice for variable background and compatible perturbations
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Profile)
open scoped ContDiff

open Comparison (SliceBall)

theorem first_theorem {b : ℝ} {φ : ℝ → State} {a τ : Family → ℝ} (hb : b ∈ fields)
    (hm : InitialTest (background b) φ a τ) :
    let d₀ := timingData hb hm
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, 27 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀,
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult b φ ε ρ d d₀ t y x l R G U ∧
          SliceBall d d₀ t x l N P b ε ρ φ
            (fun i j => rate b φ j < rate b φ i ∨
              (rate b φ i = rate b φ j ∧ (d₀ i).σ < (d₀ j).σ)) := by
  intro d₀
  obtain ⟨D,_,hs⟩ := support_radius hm.profile
  have jets (n : ℕ) : Continuous (jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n) :=
    continuous_const (y := jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n ())
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,get⟩ := first_uniform (b := fun _ : Unit => b) (φ := fun _ => φ)
    (a := fun _ => a) (τ := fun _ => τ) (fun _ => hb) continuous_const
    (fun _ => hm) jets (fun _ => hs)
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,run⟩ := get N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨ε₁,hε₁,sol⟩ := run ρ hρ 1 zero_lt_one
  obtain ⟨ε₀,hε₀,choose⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((show ∀ᶠ ε in 𝓝[>] (0:ℝ), ε ∈ Ioo 0 ε₁ from Ioo_mem_nhdsGT hε₁).and
      (order_fixed d₀ (2*d.C+3)))
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨ok,order⟩ := choose he
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := sol ε ok ()
  refine ⟨t,y,x,l,R,G,U,plane,ball.reorder ?_⟩
  intro i j less
  apply order i j
  unfold Earlier d₀
  rw [timingData_k,timingData_k]
  exact less

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.first_theorem
