import MHDFourCusp.PeakObstruction
import MHDFourCusp.PeakAttain

/-!
# Restrictions on physical velocities for every perturbation of the plane datum
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice Expansion)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

variable {I : Type*} [TopologicalSpace I] {V : I → ℝ → ℝ} {D δ : ℝ}

/-- The thresholds and the compatible ball are independent of the member of
the compact smooth family. The same conclusion applies at the smaller
ε² threshold and includes the collapse of both opposite pairs there. -/
theorem formation_below [CompactSpace I] (m : ℕ) (f : SmoothFamily V D) :
    ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ h > (0:ℝ), ∃ η > (0:ℝ), ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) ε₀,
    ∀ s, Small 2 (η*ε*Real.sqrt ε) (ε • V s) ∨ Small 2 (η*ε^2) (ε • V s) →
      Result (max m 16) N L A ρ ε (V s) (Obstruction (V s) ε η h) := by
  obtain ⟨ρ₀,hρ,N₀,hN,go⟩ := formation_near m f
  refine ⟨ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,get⟩ := all ρ hp
  refine ⟨A,hA,?_⟩
  intro h pos
  obtain ⟨δ,hd,a,b⟩ := defect_size pos
  obtain ⟨η,hη,e,he,run⟩ := get δ hd
  refine ⟨η,hη,e,he,?_⟩
  intro ε hε s low
  have small : Small 2 (η*ε*Real.sqrt ε) (ε • V s) :=
    low.elim id (fun l => l.weaken hη ⟨hε.1,hε.2.le.trans he.2⟩)
  rw [show η*ε*Real.sqrt ε = ε*(η*Real.sqrt ε) by ring] at small
  exact (run ε hε s (small.cancel (f.smooth s) hε.1)).add fun _ _ _ p =>
    p.obstruction (f.smooth s) hε.1 hd a b

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.formation_below
