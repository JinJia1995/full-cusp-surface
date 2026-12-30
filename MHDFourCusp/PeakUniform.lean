import MHDFourCusp.PeakResult

/-!
# A common ball for a family of initial velocities with fixed pressure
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

variable {I : Type*} [TopologicalSpace I] [CompactSpace I]
    {V : I → ℝ → ℝ} {a τ : I → Family → ℝ} {D : ℝ}

theorem result_family (m : ℕ)
    (hm : ∀ s, InitialTest (background b₀) (data (V s)) (a s) (τ s))
    (hj : ∀ n, Continuous (jet (fun s => (hm s).profile) n))
    (hs : ∀ s y, D < |y| → data (V s) y = 0) :
    ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ s,
      Result (max m 16) N L A ρ ε (V s) (Timing (V s) (a s) (τ s) ε K) := by
  obtain ⟨d,ρ₀,hρ₀,N₀,hN₀,go⟩ :=
    formation_uniform m (b := fun _ : I => b₀) (φ := fun s => data (V s))
      (fun _ => critical_mem) continuous_const hm hj hs
  have hd := d.positive.2.2.2.2.2.2
  refine ⟨2*d.C+3,by positivity,ρ₀,hρ₀,N₀,hN₀,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hr
  obtain ⟨C,hC,get⟩ := all ρ hr
  obtain ⟨A,cost⟩ := Comparison.uniform_bounds hC
  obtain ⟨ε₀,hε,run⟩ := get 1 one_pos
  refine ⟨A,cost.large,ε₀,hε,?_⟩
  intro ε he s
  obtain ⟨t,y,x,l,R,G,U,plane,ball⟩ := run ε he s
  exact timed (hm s) plane.neighborhood
    (ball.charts cost critical_mem (by omega) he.1 plane.neighborhood)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.result_family
