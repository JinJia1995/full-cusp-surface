import MHDFourCusp.GeneralPhysicalBall
import MHDFourCusp.GeneralFormationMainTheorem

/-!
# Formation from the four compression minima and the spacelike margin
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

/-- The pointwise initial test from the formation theorem. The minimizing
labels need no separate stationarity hypothesis. The background and the
profile need no information about an evolved solution. -/
theorem formation_from_minima (m : ℕ) {b : ℝ} {φ : ℝ → State} {a : Family → ℝ}
    (hb : 0 < b ∧ 1 ≤ b^2 ∧ b^2 ≤ 21/20) (hφ : PlaneProfile φ)
    (hk : ∀ i, 0 < rate b φ i)
    (hm : ∀ i x, x ≠ a i →
      compression (background b) φ i (a i) < compression (background b) φ i x)
    (hcurv : ∀ i, 0 < deriv (deriv (compression (background b) φ i)) (a i))
    (hgap : ∀ i j, i ≠ j →
      2*|arrival b φ i-arrival b φ j| < |c b i*arrival b φ i-c b j*arrival b φ j|) :
    let h := mem_fields.mpr hb
    let d₀ := timingData h (test h hφ hk hm hcurv hgap)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∃ t y x l R G U,
          PlaneResult b φ ε ρ d d₀ t y x l R G U ∧
          PhysicalBall A (max m 16) d d₀ t x l N P b ε ρ φ
            (fun i j => rate b φ j < rate b φ i ∨
              (rate b φ i = rate b φ j ∧ (d₀ i).σ < (d₀ j).σ)) := by
  intro h d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_theorem m h (test h hφ hk hm hcurv hgap)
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
  exact ⟨t,y,x,l,R,G,U,plane,ball.physical cost h (by omega) he.1 plane.neighborhood⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.formation_from_minima
