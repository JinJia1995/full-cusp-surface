import MHDFourCusp.PeakVariation
import MHDFourCusp.PeakPower

/-!
# Uniform timing at the smaller velocity scales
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

def prediction (U : ℝ → ℝ) (ε : ℝ) (i : Family) :=
  τ₀/ε+first U i/ε+shift₀ i

def NearTimes (U : ℝ → ℝ) (ε η δ : ℝ) (T : SurfaceData) :=
  (∀ i y, |T i y - prediction U ε i| < δ) ∧
    (Small 2 (η*ε) U → ∀ i, |first U i/ε| < δ)

variable {U : ℝ → ℝ} {a τ : Family → ℝ} {T : SurfaceData} {ε δ η K : ℝ}

theorem estimate_timing (hu : ContDiff ℝ ∞ U)
    (hm : InitialTest (background b₀) (data U) a τ)
    (g : ∀ i, Confined i (a i) (τ i)) (ht : Timing U a τ ε K T)
    (hε : 0 < ε) (little : K*ε < δ/3) (small : Small 2 (η*Real.sqrt ε) U)
    (hc : ∀ i, |corr (data U) i (a i) (τ i)-shift₀ i| < δ/3)
    (size : ∀ i, cost i*η^2 < δ/3 ∧ response i/peak^2*η < δ) :
    NearTimes U ε η δ T := by
  constructor
  · intro i y
    have m : Localization.Minimum (P U i) (a i) (τ i) := Localization.of_initial_test hm i
    have v := variation_time hu small m (g i)
    rw [mul_pow,Real.sq_sqrt hε.le,← mul_assoc] at v
    have b : |τ i/ε-τ₀/ε-first U i/ε| < δ/3 := by
      rw [← sub_div,← sub_div,abs_div,abs_of_pos hε,div_lt_iff₀ hε]
      exact v.trans_lt (mul_lt_mul_of_pos_right (size i).1 hε)
    unfold prediction
    apply abs_lt.mpr
    constructor <;> linarith only [abs_lt.mp b,abs_lt.mp (hc i),abs_le.mp (ht i y),little]
  · intro h i
    rw [abs_div,abs_of_pos hε,div_lt_iff₀ hε]
    have a := first_bound h i
    rw [← mul_assoc] at a
    exact a.trans_lt (mul_lt_mul_of_pos_right (size i).2 hε)

theorem choose_size (hδ : 0 < δ) {r : ℝ} (hr : 0 < r) :
    ∃ η ∈ Ioc (0:ℝ) r, ∀ i, cost i*η^2 < δ/3 ∧ response i/peak^2*η < δ := by
  have g : ∀ᶠ t in 𝓝 (0:ℝ), ∀ i, cost i*t^2 < δ/3 ∧ response i/peak^2*t < δ := by
    refine eventually_all.mpr fun i => Eventually.and ?_ ?_
    · have f : Continuous (fun t => cost i*t^2) := by fun_prop
      exact f.continuousAt.eventually_lt continuousAt_const (by simpa using div_pos hδ (by norm_num : (0:ℝ)<3))
    have f : Continuous (fun t => response i/peak^2*t) := by fun_prop
    exact f.continuousAt.eventually_lt continuousAt_const (by simpa using hδ)
  obtain ⟨e,he,_,ok⟩ := right_interval g
  have p := lt_min he hr
  exact ⟨_,⟨p,min_le_right _ _⟩,ok _ ⟨p.le,min_le_left _ _⟩⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.estimate_timing
#print axioms MHDFourCusp.MHD.General.OnePeak.choose_size
