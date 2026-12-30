import MHDFourCusp.PeakRank

/-!
# All twenty-four orders with one pressure maximum and arbitrarily small fixed velocities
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

/-- Velocity chosen before ε. Arbitrary finite smooth seminorms are small,
on a common compact subset of the open interval (-1,1). -/
theorem formation_fixed (m n : ℕ) {η : ℝ} (hη : 0 < η) (r : Rank) :
    ∃ V, Local V ∧ Small n η V ∧ ∃ c > (0:ℝ),
    ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      Result (max m 16) N L A ρ ε V (Ranked r (c/ε)) := by
  obtain ⟨v,u,D,hit,_⟩ := targets (slots r)
  obtain ⟨g,hg,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_path m v u
  have small := path_small (tilt_local v) (height_local u) n hη
  have b : ∀ᶠ t in 𝓝 (0:ℝ), 4*K*t < 1 :=
    (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const (by norm_num)
  have p : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,sv,lt,le⟩ :=
    (p.and ((small.and (b.and (gt_mem_nhds hg))).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨e,he,size⟩ := fixed_size ht lt
  refine ⟨velocity v u t,velocity_local v u t,sv,t^2/2,by positivity,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hp
  obtain ⟨A,hA,E,hE,run⟩ := all ρ hp
  refine ⟨A,hA,min E e,lt_min hE he,?_⟩
  intro ε hε
  obtain ⟨l,h⟩ := lt_min_iff.mp hε.2
  exact (run ε ⟨hε.1,l⟩ t ⟨ht.le,le.le⟩).add fun _ =>
    fixed_order hε.1 hit (size ε ⟨hε.1,h⟩)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.formation_fixed
