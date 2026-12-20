import EulerSymbols
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Recovering density and pressure from the sound variable

Set γ = 2κ+1 and q = ρ^κ. In the normalization p = κ²ρ^γ/γ
the derivative of the pressure with respect to density is (κq)².
The derivatives with respect to q convert the symmetric equations
to the usual mass and momentum equations.
-/
namespace Cusp.Euler
noncomputable section

def density (κ q : ℝ) : ℝ := q ^ (1/κ : ℝ)

def pressure (κ q : ℝ) : ℝ := κ^2 / (2*κ+1) * (density κ q) ^ (2*κ+1 : ℝ)

variable {κ q : ℝ}

theorem density_pos (hq : 0 < q) : 0 < density κ q := Real.rpow_pos_of_pos hq _

theorem density_deriv (hk : 0 < κ) (hq : 0 < q) :
    HasDerivAt (density κ) (density κ q / (κ*q)) q := by
  refine (Real.hasDerivAt_rpow_const (p := 1/κ) (Or.inl hq.ne')).congr_deriv ?_
  rw [Real.rpow_sub_one hq.ne',density]
  field_simp

theorem pressure_density_deriv (hk : 0 < κ) (hq : 0 < q) :
    HasDerivAt (fun ρ : ℝ => κ^2 / (2*κ+1) * ρ ^ (2*κ+1 : ℝ))
      ((κ*q)^2) (density κ q) := by
  have hp := density_pos (κ := κ) hq
  have power : (density κ q) ^ (2*κ : ℝ) = q^2 := by
    rw [density,← Real.rpow_mul hq.le,show 1/κ * (2*κ) = 2 by field_simp,Real.rpow_two]
  refine ((Real.hasDerivAt_rpow_const (p := 2*κ+1) (Or.inl hp.ne')).const_mul
    (κ^2 / (2*κ+1))).congr_deriv ?_
  rw [add_sub_cancel_right,power,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem pressure_deriv (hk : 0 < κ) (hq : 0 < q) :
    HasDerivAt (pressure κ) (κ*q*density κ q) q := by
  refine ((pressure_density_deriv hk hq).comp q (density_deriv hk hq)).congr_deriv ?_
  field_simp
  ring

end
end Cusp.Euler
