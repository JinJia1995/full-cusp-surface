import MHDFourCusp.GeneralPhysicalMinima
import MHDFourCusp.GeneralFormationUniformTheorem

/-!
# One amplitude threshold and one set of physical estimates for the compact initial test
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

/-- Uniform version of the initial test on a compact parameter space.
Neither continuity of the minimizing labels nor separation of all times
is an additional hypothesis. The gap γ only selects strict comparisons. -/
theorem uniform_from_minima (m : ℕ) {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {b : I → ℝ} {φ : I → ℝ → State} {a : I → Family → ℝ} {D : ℝ}
    (hb : ∀ s, 0 < b s ∧ 1 ≤ (b s)^2 ∧ (b s)^2 ≤ 21/20) (hc : Continuous b)
    (hφ : ∀ s, PlaneProfile (φ s)) (hf : ∀ n, Continuous (jet hφ n))
    (hs : ∀ s y, D < |y| → φ s y = 0) (hk : ∀ s i, 0 < rate (b s) (φ s) i)
    (hm : ∀ s i x, x ≠ a s i →
      compression (background (b s)) (φ s) i (a s i) < compression (background (b s)) (φ s) i x)
    (hcurv : ∀ s i, 0 < deriv (deriv (compression (background (b s)) (φ s) i)) (a s i))
    (hgap : ∀ s i j, i ≠ j →
      2*|arrival (b s) (φ s) i-arrival (b s) (φ s) j| <
        |c (b s) i*arrival (b s) (φ s) i-c (b s) j*arrival (b s) (φ s) j|) :
    let h := fun s => mem_fields.mpr (hb s)
    let tests := fun s => test (h s) (hφ s) (hk s) (hm s) (hcurv s) (hgap s)
    let d₀ := fun s => timingData (h s) (tests s)
    ∃ d : PlaneBounds, ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
      ∀ N ≥ N₀, ∃ P : ℕ, 0 < P ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
        ∀ γ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s, ∃ t y x l R G U,
          PlaneResult (b s) (φ s) ε ρ d (d₀ s) t y x l R G U ∧
          PhysicalBall A (max m 16) d (d₀ s) t x l N P (b s) ε ρ (φ s)
            (fun i j => EarlierBy (d₀ s i) (d₀ s j) γ) := by
  intro h tests d₀
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ := formation_uniform m h hc tests hf hs
  refine ⟨d,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hN
  obtain ⟨P,hP,get⟩ := go N hN
  refine ⟨P,hP,?_⟩
  intro ρ hρ
  obtain ⟨C,hC,all⟩ := get ρ hρ
  obtain ⟨A,cost⟩ := uniform_bounds hC
  refine ⟨A,cost.large,?_⟩
  intro γ hg
  obtain ⟨ε₀,hε₀,run⟩ := all γ hg
  refine ⟨ε₀,hε₀,?_⟩
  intro ε he s
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he s
  exact ⟨t,y,x,l,R,G,U,plane,ball.physical cost (h s) (by omega) he.1 plane.neighborhood⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.uniform_from_minima
