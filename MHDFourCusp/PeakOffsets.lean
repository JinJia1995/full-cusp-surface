import MHDFourCusp.PeakGaps
import MHDFourCusp.PeakTargets

/-!
# Arbitrary bounded offsets about the same leading initial pressure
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

variable {v u : ℝ → ℝ} {d : Family → ℝ} {K D ε : ℝ} {T : SurfaceData}

theorem bounded_times (h : TimeEstimate v u (Real.sqrt ε) ε K T)
    (hd : ∀ i, offset v u i = D + (d i-shift₀ i)) (hk : 0 < K) (he : 0 < ε)
    (le : ε ≤ Real.sqrt ε) (gap : ∀ i j, d i < d j → 4*(3*K)*Real.sqrt ε < d j-d i)
    (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i)) :
    Bounded d D ε (3*K) T := by
  have err (i : Family) (y : FullCover.Angles) :
      |T i y - (τ₀/ε+D+d i)| ≤ 3*K*Real.sqrt ε := by
    have a := h i y
    rw [hd,pow_succ (Real.sqrt ε) 2,Real.sq_sqrt he.le,
      mul_div_cancel_right₀ _ he.ne',mul_div_cancel_left₀ _ he.ne',
      show τ₀/ε+(D+(d i-shift₀ i))+shift₀ i = τ₀/ε+D+d i by ring] at a
    exact a.trans (by linarith only [mul_le_mul_of_nonneg_left le hk.le])
  refine ⟨err,?_⟩
  intro i j hij
  apply before hp hc
  intro y z
  linarith only [(abs_le.mp (err i y)).2,(abs_le.mp (err j z)).1,gap i j hij]

theorem physical_velocity (U V : ℝ → ℝ) (x ε : ℝ) (he : 0 ≤ ε) :
    ε * path U V (Real.sqrt ε) x = ε*Real.sqrt ε*U x + ε^2*V x := by
  rw [path,Real.sq_sqrt he]
  ring

/-- One pair of fixed smooth velocities realizes four arbitrary bounded
time offsets up to a common translation. The coefficient of ε^(3/2)
can be zero when the offsets obey the compatibility equality. -/
theorem formation_offsets (m : ℕ) (d : Family → ℝ) :
    ∃ V₁ V₂ : ℝ → ℝ, Local V₁ ∧ Local V₂ ∧ (Balanced d → V₁ = 0) ∧
    ∃ D : ℝ, ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀,
      (∀ x, ε * path V₁ V₂ (Real.sqrt ε) x = ε*Real.sqrt ε*V₁ x + ε^2*V₂ x) ∧
      Result (max m 16) N L A ρ ε (path V₁ V₂ (Real.sqrt ε)) (Bounded d D ε K) := by
  obtain ⟨v,u,D,hit,zero⟩ := targets (fun i => d i-shift₀ i)
  obtain ⟨r,hr,K,hK,ρ₀,hρ,N₀,hN,go⟩ := formation_path m v u
  obtain ⟨e,he,size⟩ := small_sqrt d (3*K) hr
  refine ⟨tilt v,height u,tilt_local v,height_local u,fun h => zero (subtract_shift h),
    D,3*K,by positivity,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hρ'
  obtain ⟨A,hA,E,hE,run⟩ := all ρ hρ'
  refine ⟨A,hA,min E e,lt_min hE he,?_⟩
  intro ε hε
  obtain ⟨lt,small⟩ := lt_min_iff.mp hε.2
  obtain ⟨ok,le,g⟩ := size ε ⟨hε.1,small⟩
  refine ⟨fun x => physical_velocity _ _ x _ hε.1.le,?_⟩
  exact (run ε ⟨hε.1,lt⟩ _ ok).add fun _ hp hc h => bounded_times h hit hK hε.1 le g hp hc

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.bounded_times
#print axioms MHDFourCusp.MHD.General.OnePeak.physical_velocity
#print axioms MHDFourCusp.MHD.General.OnePeak.formation_offsets
