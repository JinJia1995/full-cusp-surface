import MHDFourCusp.PeakSlope

/-!
# Quadratic error in the rate at the moving minimum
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

theorem square_bound {y A : ℝ} :
    A*r*|y| - curvature/4*y^2 ≤ A^2/curvature*r^2 := by
  rw [div_mul_eq_mul_div (A^2),le_div_iff₀ curvature_pos]
  have e := sq_nonneg (curvature*|y| - 2*A*r)
  rw [sub_sq,mul_pow curvature,sq_abs] at e
  linarith only [e]

theorem variation_rate (hu : ContDiff ℝ ∞ U) (h : Small 2 r U)
    (m : Localization.Minimum (P U i) x τ) (g : Confined i x τ) :
    |-P U i x - peak + response i*deriv U (a₀ i)| ≤ response i^2/curvature * r^2 := by
  rw [abs_of_nonneg (rate_range hu h m).2,compression_eq hu]
  have a := mul_le_mul_of_nonneg_left (abs_le.mp (h.lip hu (a₀ i) x)).1 (response_pos i).le
  linarith only [a,g.1,square_bound (r := r) (A := response i) (y := x-a₀ i)]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.square_bound
#print axioms MHDFourCusp.MHD.General.OnePeak.variation_rate
