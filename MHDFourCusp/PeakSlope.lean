import MHDFourCusp.PeakTests

/-!
# Two derivatives suffice for the first variation of the leading rate
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {U : ℝ → ℝ} {r x τ : ℝ} {i : Family}

theorem Small.value (h : Small 2 r U) (x : ℝ) : |U x| ≤ r := by
  simpa only [iteratedDeriv_zero] using (h 0 (by decide) x).le

theorem Small.slope (h : Small 2 r U) (x : ℝ) : |deriv U x| ≤ r := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using (h 1 (by decide) x).le

theorem Small.lip (h : Small 2 r U) (hu : ContDiff ℝ ∞ U) (a x : ℝ) :
    |deriv U x - deriv U a| ≤ r * |x-a| := by
  have c := (contDiff_infty_iff_deriv.mp hu).2.differentiable (by simp)
  have b (y : ℝ) (_ : y ∈ (univ : Set ℝ)) : ‖deriv (deriv U) y‖ ≤ r := by
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero,Real.norm_eq_abs] using (h 2 le_rfl y).le
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun y _ => c y) b (mem_univ a) (mem_univ x)

theorem Small.weighted (h : Small 2 r U) (i : Family) (x : ℝ) :
    |response i * deriv U x| ≤ response i * r := by
  rw [abs_mul,abs_of_pos (response_pos i)]
  exact mul_le_mul_of_nonneg_left (h.slope x) (response_pos i).le

theorem rate_range (hu : ContDiff ℝ ∞ U) (h : Small 2 r U)
    (m : Localization.Minimum (P U i) x τ) :
    |peak - -P U i x| ≤ response i*r ∧
      0 ≤ -P U i x - peak + response i*deriv U (a₀ i) := by
  have a := min_le m (a₀ i)
  have b := min_le (minimum i) x
  rw [compression_eq hu i (a₀ i),value] at a
  rw [value] at b
  refine ⟨abs_le.mpr ⟨?_,?_⟩,by linarith only [a]⟩
  · rw [compression_eq hu]
    linarith only [b,(abs_le.mp (h.weighted i x)).1]
  · linarith only [a,(abs_le.mp (h.weighted i (a₀ i))).2]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Small.value
#print axioms MHDFourCusp.MHD.General.OnePeak.Small.slope
#print axioms MHDFourCusp.MHD.General.OnePeak.Small.lip
#print axioms MHDFourCusp.MHD.General.OnePeak.Small.weighted
#print axioms MHDFourCusp.MHD.General.OnePeak.rate_range
