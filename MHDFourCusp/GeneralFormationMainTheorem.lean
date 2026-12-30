import MHDFourCusp.GeneralIncomingBall
import MHDFourCusp.GeneralFormationUniformTheorem
import MHDFourCusp.GeneralFormationFirstTheorem

/-!
# General four-cusp formation theorem for the full compatible Sobolev ball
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

/-- Formation from the general initial test for any fixed profile and magnetic field.
The pressure charts, exact coefficients, high-order graphs and complete first slice
all belong to the same greatest development for each compatible perturbation. -/
theorem formation_theorem (m : ℕ) {b : ℝ} {φ : ℝ → State} {a τ : Family → ℝ} (hb : b ∈ fields)
    (hm : InitialTest (background b) φ a τ) :
    let d₀ := timingData hb hm
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀,
        ∃ C : Set (PencilBounds × IncomingBounds), C.Finite ∧
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult b φ ε ρ d d₀ t y x l R G U ∧
          FormationBall C (max m 16) d d₀ t x l N P b ε ρ φ
            (fun i j => rate b φ j < rate b φ i ∨
              (rate b φ i = rate b φ j ∧ (d₀ i).σ < (d₀ j).σ)) := by
  intro d₀
  obtain ⟨D,_,hs⟩ := support_radius hm.profile
  have jets (n : ℕ) : Continuous (jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n) :=
    continuous_const (y := jet (φ := fun _ : Unit => φ) (fun _ => hm.profile) n ())
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,get⟩ := formation_uniform m (b := fun _ : Unit => b) (φ := fun _ => φ)
    (a := fun _ => a) (τ := fun _ => τ) (fun _ => hb) continuous_const
    (fun _ => hm) jets (fun _ => hs)
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,run⟩ := get N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,all⟩ := run ρ hρ
  refine ⟨C,hC,?_⟩
  obtain ⟨ε₁,hε₁,sol⟩ := all 1 zero_lt_one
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
#print axioms MHDFourCusp.MHD.General.formation_theorem
