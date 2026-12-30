import MHDFourCusp.PeakFixed

/-!
# All rankings realized by longitudinal velocity of size ε to the power 3/2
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

open Prescribed (Rank)

theorem Bounded.ranked {D ε K : ℝ} {r : Rank} {T : SurfaceData}
    (h : Bounded (slots r) D ε K T) : Ranked r (1/2) T := by
  intro i j lt
  have e := step lt
  obtain ⟨y,z,hi,hj,g⟩ := h.2 i j (by linarith only [e])
  exact ⟨y,z,hi,hj,by linarith only [e,g]⟩

theorem formation_small (m : ℕ) : Fintype.card Rank = 24 ∧ ∀ r : Rank,
    ∃ V₁ V₂ : ℝ → ℝ, Local V₁ ∧ Local V₂ ∧
    ∃ D : ℝ, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      (∀ x, ε * path V₁ V₂ (Real.sqrt ε) x = ε*Real.sqrt ε*V₁ x + ε^2*V₂ x) ∧
      Result (max m 16) N L A ρ ε (path V₁ V₂ (Real.sqrt ε))
        (fun T => Bounded (slots r) D ε K T ∧ Ranked r (1/2) T) := by
  refine ⟨Prescribed.rank_count,?_⟩
  intro r
  obtain ⟨V₁,V₂,h₁,h₂,_,D,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_offsets m (slots r)
  refine ⟨V₁,V₂,h₁,h₂,D,K,hK,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,e,he,run⟩ := all ρ hp
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε
  exact ⟨(run ε hε).1,(run ε hε).2.add fun _ _ _ h => ⟨h,h.ranked⟩⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Bounded.ranked
#print axioms MHDFourCusp.MHD.General.OnePeak.formation_small
