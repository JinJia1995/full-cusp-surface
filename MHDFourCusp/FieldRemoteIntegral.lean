import MHDFourCusp.FieldRemoteSquare

/-!
# Scaling the core and changing variables in the six crossing integrals
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

open MeasureTheory
variable {i j : Family}

def ray (V : ℝ → ℝ) (a r u : ℝ) := deriv V (a+u) * deriv V (a+r*u)

theorem along_ray (V : ℝ → ℝ) (a : ℝ) (h : 0 < Δ b₀ i j) (k : Family) :
    crossing V a b₀ i j k =
      (Δ b₀ i j)⁻¹ * ∫ u in Ioi (0:ℝ), ray V a (rayRatio i j k) u := by
  have e := integral_comp_mul_left_Ioi (ray V a (rayRatio i j k)) 0 h
  rw [mul_zero,smul_eq_mul] at e
  rw [← e,crossing]
  have r (t : ℝ) : rayRatio i j k * (Δ b₀ i j*t) = Δ b₀ i k*t := by
    rw [rayRatio,← mul_assoc,div_mul_cancel₀ _ h.ne']
  simp only [ray,r]

theorem initial_eq (r : ℝ) :
    (∫ u in Ioi (0:ℝ), initial r u) = ell * ∫ u in Ioi (0:ℝ), ray ψ q r u := by
  have e := integral_comp_mul_left_Ioi (ray ψ q r) 0 (inv_pos.mpr ell_pos)
  rw [mul_zero,inv_inv,smul_eq_mul] at e
  rw [← e]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  have g (v : ℝ) : (point + v - 0)/ell = q + ell⁻¹*v := by
    rw [point,sub_zero,add_div,mul_div_cancel_left₀ _ ell_pos.ne',div_eq_inv_mul]
  dsimp only
  rw [initial,slope,slope,g,g,ray,mul_left_comm ell⁻¹ r]

theorem ordinary_integral (θ r : ℝ) (h : Ordinary r) :
    (∫ u in Ioi (0:ℝ), along θ r u) = ell * ∫ u in Ioi (0:ℝ), ray ψ q r u := by
  rw [← initial_eq]
  exact setIntegral_congr_fun measurableSet_Ioi fun u hu =>
    along_ordinary θ (mem_Ioi.mp hu).le h

theorem matched_integral (θ : ℝ) :
    (∫ u in Ioi (0:ℝ), along θ ratio u) =
      ell * (∫ u in Ioi (0:ℝ), ray ψ q ratio u) + θ^2 * (width * energy) := by
  have e := setIntegral_congr_fun (μ := volume) (f := along θ ratio)
    (g := fun u => initial ratio u + θ^2 * extra u) (measurableSet_Ioi (a := (0:ℝ)))
      (fun _ hu => along_ratio θ (mem_Ioi.mp hu).le)
  rw [e,integral_add (initial_integrable ratio).integrableOn
    (extra_integrable.const_mul (θ^2)).integrableOn,initial_eq,integral_const_mul,extra_eq]

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.along_ray
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.initial_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ordinary_integral
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.matched_integral
