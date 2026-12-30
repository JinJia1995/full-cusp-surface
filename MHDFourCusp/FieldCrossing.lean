import MHDFourCusp.FieldRayIntegral
import MHDFourCusp.FieldCoefficients

/-!
# The profile integrals in the two critical time shifts
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MeasureTheory
variable {V : ℝ → ℝ} {q b δ : ℝ}
variable {i j k : Family}

/-- The symmetric crossing integral I_jk at the positive minimizing label. -/
def crossing (V : ℝ → ℝ) (q b : ℝ) (i j k : Family) :=
  ∫ t in Ioi (0:ℝ), deriv V (q+Δ b i j*t) * deriv V (q+Δ b i k*t)

theorem cross_swap (V : ℝ → ℝ) (q b : ℝ) (i j k : Family) :
    crossing V q b i j k = crossing V q b i k j := by
  unfold crossing
  congr 1
  exact funext fun _ => mul_comm _ _

theorem Shape.cross_self (h : Shape V q) (hb : b ∈ fields) (ne : i ≠ j) :
    crossing V q b i i j = strength V q * V q / Δ b i j := by
  have e : Δ b i i = 0 := sub_self _
  simp only [crossing,e,zero_mul,add_zero,integral_const_mul,h.oriented (distinct_gap hb ne)]
  unfold strength
  ring

theorem Shape.cross_bound (h : Shape V q) (hd : 0 < Δ b i j) (k : Family) :
    |crossing V q b i j k| ≤ strength V q * tail V q / Δ b i j := by
  have bound (t : ℝ) :
      ‖deriv V (q+Δ b i j*t) * deriv V (q+Δ b i k*t)‖ ≤
        strength V q * |deriv V (q+Δ b i j*t)| := by
    rw [Real.norm_eq_abs,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.slope_le _) (abs_nonneg _)
  have hr := ((h.ray_integrable hd.ne').abs.const_mul (strength V q))
  have e := norm_integral_le_of_norm_le (hr.integrableOn (s := Ioi (0:ℝ)))
    (Eventually.of_forall bound)
  rw [Real.norm_eq_abs,integral_const_mul,abs_ray V q hd,← mul_div_assoc] at e
  exact e

theorem Shape.height (h : Shape V q) (hv : ∀ x, 0 ≤ V x) : 0 < V q := by
  by_contra! le
  have hm : IsLocalMin V q := Eventually.of_forall fun x => le.trans (hv x)
  have z := h.amplitude
  rw [strength,hm.deriv_eq_zero,neg_zero] at z
  exact lt_irrefl _ z

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.cross_swap
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.cross_self
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.cross_bound
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.height
