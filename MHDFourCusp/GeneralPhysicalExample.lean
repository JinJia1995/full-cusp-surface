import MHDFourCusp.GeneralPhysicalBall
import MHDFourCusp.GeneralFormationMainTheorem

/-!
# Recover the fixed example and its strict order from the general initial test
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open Comparison (PhysicalBall uniform_bounds)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100

/-- For the specified profile the four rates are distinct. The comparison
does not depend on the subleading time correction. -/
theorem example_order (σ : Family → ℝ) (i j : Family) :
    (rate 1 profile j < rate 1 profile i ∨
      (rate 1 profile i = rate 1 profile j ∧ σ i < σ j)) ↔ j.index < i.index := by
  have mono {i j : Family} (h : i.index < j.index) : i.k < j.k :=
    mul_lt_mul_of_pos_left (Family.A_strict h) Bump.m_pos
  rw [rate_one,rate_one]
  refine ⟨?_,fun h => Or.inl (mono h)⟩
  intro earlier
  rcases lt_trichotomy j.index i.index with low | eq | high
  · exact low
  · have same := Family.index_injective eq
    subst j
    simp at earlier
  · have lt := mono high
    exact (earlier.elim lt.asymm (fun h => lt.ne h.1)).elim

/-- Specialization of the general result to the original datum. The time
and position coefficients are exactly those in the fixed-profile expansion. -/
theorem formation_example (m : ℕ) :
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult 1 profile ε ρ d Linearized.timingData t y x l R G U ∧
          PhysicalBall A (max m 16) d Linearized.timingData t x l N P 1 ε ρ profile
            (fun i j => j.index < i.index) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_theorem m one_mem_fields example_test
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,ε₀,hε₀,run⟩ := get ρ hρ
  obtain ⟨A,cost⟩ := uniform_bounds hC
  refine ⟨A,cost.large,ε₀,hε₀,?_⟩
  intro ε he
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he
  have eq := funext timingData_one
  rw [eq] at plane ball
  have order : (fun i j => rate 1 profile j < rate 1 profile i ∨
      (rate 1 profile i = rate 1 profile j ∧
        (Linearized.timingData i).σ < (Linearized.timingData j).σ)) =
      (fun i j => j.index < i.index) :=
    funext fun i => funext fun j => propext (example_order (fun a => (Linearized.timingData a).σ) i j)
  rw [order] at ball
  exact ⟨t,y,x,l,R,G,U,plane,ball.physical cost one_mem_fields (by omega) he.1 plane.neighborhood⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.example_order
#print axioms MHDFourCusp.MHD.General.formation_example
