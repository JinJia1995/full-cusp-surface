import MHDFourCusp.PeakApproximation

/-!
# A uniform prediction for the full ball on a compact smooth family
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

theorem formation_near [CompactSpace I] (m : ℕ) (h : SmoothFamily V D) :
    ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∀ δ > (0:ℝ), ∃ η > (0:ℝ), ∃ ε₀ ∈ Ioc (0:ℝ) 1, ∀ ε ∈ Ioo (0:ℝ) ε₀,
    ∀ s, Small 2 (η*Real.sqrt ε) (V s) →
      Result (max m 16) N L A ρ ε (V s) (NearTimes (V s) ε η δ) := by
  obtain ⟨r,hr,valid⟩ := h.tests
  let S := {s | ∀ x, |V s x| ≤ r}
  letI : CompactSpace S := isCompact_iff_compactSpace.mp (h.low r).isCompact
  have f := h.pullback (continuous_subtype_val (p := fun s => s ∈ S))
  choose x τ test near using fun s : S => valid s.val s.property
  obtain ⟨K,hK,ρ₀,hρ,N₀,hN,go⟩ := result_family m test
    (f.pair_jets (fun s => (test s).profile)) f.support
  refine ⟨ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,?_⟩
  intro δ hδ
  have pos : 0 < δ/3 := by positivity
  obtain ⟨a,ha,ok⟩ := f.correction test pos
  obtain ⟨η,hη,size⟩ := choose_size hδ (lt_min hr ha)
  refine ⟨η,hη.1,min 1 (min e (δ/3/K)),⟨lt_min one_pos
    (lt_min he (div_pos pos hK)),min_le_left _ _⟩,?_⟩
  intro ε hε s small
  obtain ⟨one,rest⟩ := lt_min_iff.mp hε.2
  obtain ⟨lt,hk⟩ := lt_min_iff.mp rest
  have low (y : ℝ) : |V s y| ≤ min r a := (small.value y).trans
    ((mul_le_of_le_one_right hη.1.le (Real.sqrt_le_one.mpr one.le)).trans hη.2)
  let i : S := ⟨s,fun y => (le_min_iff.mp (low y)).1⟩
  have close := ok i (fun y => (le_min_iff.mp (low y)).2)
  exact (run ε ⟨hε.1,lt⟩ i).add fun _ _ _ b =>
    estimate_timing (h.smooth s) (test i) (near i) b hε.1
      (by rw [mul_comm]; exact (lt_div_iff₀ hK).mp hk) small close size

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.formation_near
