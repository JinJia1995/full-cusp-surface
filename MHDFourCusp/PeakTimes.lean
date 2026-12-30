import MHDFourCusp.PeakUniform

/-!
# One two-parameter estimate for fixed profiles and for t equal to the square root of ε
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

def TimeEstimate (v u : ℝ → ℝ) (t ε K : ℝ) (T : SurfaceData) :=
  ∀ i y, |T i y - (τ₀/ε+offset v u i*t^2/ε+shift₀ i)| ≤ K*(ε+t+t^3/ε)

variable {v u : ℝ → ℝ} {a τ : Family → ℝ} {C K B t ε : ℝ} {T : SurfaceData}

theorem combined (hc : 0 < C) (hk : 0 < K) (hb : 0 < B) (ht : 0 ≤ t) (he : 0 < ε)
    (control : ∀ i, Control v u i C t (a i) (τ i))
    (correction : ∀ i, |corr (data (velocity v u t)) i (a i) (τ i) - shift₀ i| ≤ B*t)
    (h : Timing (velocity v u t) a τ ε K T) : TimeEstimate v u t ε (C+K+B) T := by
  intro i y
  have e := div_le_div_of_nonneg_right (control i).time he.le
  have eq (z : ℝ) : |z|/ε = |z/ε| := by rw [abs_div,abs_of_pos he]
  rw [eq] at e
  have p : C*t^3/ε = C*(t^3/ε) := mul_div_assoc _ _ _
  rw [p,sub_div,sub_div] at e
  have m₁ : K*ε ≤ (C+K+B)*ε :=
    mul_le_mul_of_nonneg_right (by linarith only [hc,hb]) he.le
  have m₂ : B*t ≤ (C+K+B)*t :=
    mul_le_mul_of_nonneg_right (by linarith only [hc,hk]) ht
  have m₃ : C*(t^3/ε) ≤ (C+K+B)*(t^3/ε) :=
    mul_le_mul_of_nonneg_right (by linarith only [hb,hk]) (by positivity)
  rw [abs_le]
  constructor <;> linarith only [m₁,m₂,m₃,abs_le.mp e,abs_le.mp (correction i),abs_le.mp (h i y)]

theorem formation_path (m : ℕ) (v u : ℝ → ℝ) :
    ∃ r > (0:ℝ), ∃ K > (0:ℝ), ∃ ρ₀ > (0:ℝ), ∃ N₀ : ℕ, max m 16+11 ≤ N₀ ∧
    ∀ N ≥ N₀, ∃ L : ℕ, 0 < L ∧ ∀ ρ ∈ Ioc (0:ℝ) ρ₀, ∃ A ≥ (1:ℝ),
    ∃ ε₀ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₀, ∀ t ∈ Icc (0:ℝ) r,
      Result (max m 16) N L A ρ ε (velocity v u t) (TimeEstimate v u t ε K) := by
  obtain ⟨C,hC,r,hr,h₁,a,τ,test⟩ := family v u
  letI : CompactSpace (Segment r) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨B,hB,shift⟩ := control_shift v u hC
  obtain ⟨K,hK,ρ₀,hρ,N₀,hN,go⟩ :=
    result_family m (V := fun s : Segment r => velocity v u s)
      (fun s => (test s).1) (path_jets (tilt_local v) (height_local u) continuous_subtype_val)
      (fun s => (velocity_local v u s).support)
  refine ⟨r,hr,C+K+B,by positivity,ρ₀,hρ,N₀,hN,?_⟩
  intro N hn
  obtain ⟨L,hL,all⟩ := go N hn
  refine ⟨L,hL,?_⟩
  intro ρ hρ'
  obtain ⟨A,hA,e,he,run⟩ := all ρ hρ'
  refine ⟨A,hA,e,he,?_⟩
  intro ε hε t ht
  let s : Segment r := ⟨t,ht⟩
  have c := (test s).2
  exact (run ε hε s).add fun _ _ _ =>
    combined hC hK hB ht.1 hε.1 c (fun i => shift i t _ _ ⟨ht.1,ht.2.trans h₁⟩ (c i))

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.combined
#print axioms MHDFourCusp.MHD.General.OnePeak.formation_path
