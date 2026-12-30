import MHDFourCusp.ConeSpeed

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.GraphStep

/-- Coercivity of the time form at a smooth fixed spatial graph.
The slope is in the dual norm of the spatial maximum norm. -/
theorem full_slope_time_form {u : State} (hu : u ∈ Ω)
    (hSpeed : ∀ j : Fin 3, |u (v j)| + ConeSpeed.speed u ≤ 7/4)
    (a : Fin 3 → ℝ) (ha : ∑ j, |a j| ≤ 9/16) (z : State) :
    (1/64 : ℝ) * metric u z z ≤
      metric u z z - ∑ j, a j * metric u (symbol j u z) z := by
  have hz := ConeSpeed.metric_nonneg hu z
  have hOne (j : Fin 3) :
      a j * metric u (symbol j u z) z ≤ |a j| * ((7/4 : ℝ) * metric u z z) := by
    calc
      a j * metric u (symbol j u z) z ≤ |a j * metric u (symbol j u z) z| :=
        le_abs_self _
      _ = |a j| * |metric u (symbol j u z) z| := abs_mul _ _
      _ ≤ |a j| * ((7/4 : ℝ) * metric u z z) :=
        mul_le_mul_of_nonneg_left
          ((ConeSpeed.symbol_bound j hu z).trans (mul_le_mul_of_nonneg_right (hSpeed j) hz))
          (abs_nonneg _)
  have hSum : (∑ j, a j * metric u (symbol j u z) z) ≤
      (9/16 : ℝ) * ((7/4 : ℝ) * metric u z z) := by
    calc
      _ ≤ ∑ j, |a j| * ((7/4 : ℝ) * metric u z z) :=
        Finset.sum_le_sum (fun j _ => hOne j)
      _ = (∑ j, |a j|) * ((7/4 : ℝ) * metric u z z) := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (mul_nonneg (by norm_num) hz)
  linarith only [hSum]

end MHDFourCusp.MHD.GraphStep

#print axioms MHDFourCusp.MHD.GraphStep.full_slope_time_form
