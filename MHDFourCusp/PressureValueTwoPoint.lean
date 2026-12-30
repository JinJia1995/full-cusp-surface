import MHDFourCusp.ValueAmplitudeTest
import MHDFourCusp.PressureOperator
import MHDFourCusp.ScaleSelection
import MHDFourCusp.PressureComposition
import MHDFourCusp.PressureTopUniform

/-! Two fixed physical value equations bound the scaled one. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set
open PressureRows (Eigen)
open scoped ContDiff

abbrev valueRhs (e : Eigen) := ValueRate.rhs (symbols e)

theorem symbols_value_amplitude (e : Eigen) (a : ℝ) :
    symbols (e.scaled a) = ValueRate.amplitudeSymbols (symbols e) a := rfl

theorem column_test_scaled {e : Eigen} {K : Set Q}
    {M H a : ℝ} (g : StripNorm.UniformTest (symbols e) Top.form K M H)
    (ha : 0 < a) (hu : a ≤ 1) :
    StripNorm.UniformTest (symbols (e.scaled a)) Top.form K (M/a^2) H := by
  rw [symbols_value_amplitude]
  exact ValueRate.amplitude_test g ha hu

theorem valueRhs_two_point (e : Eigen) (z : Q) {a : ℝ} (ha : a ≠ 0) :
    a • valueRhs (e.scaled a) z =
      (2-a) • valueRhs (e.scaled 1) z + (2*(a-1)) • valueRhs (e.scaled 2) z :=
  ValueRate.valueRhs_two_point (symbols e) z ha

theorem valueRhs_two_point_deriv (e : Eigen) (z : Q) (hr : (symbols e).RegularAt z)
    {a : ℝ} (ha : a ≠ 0) (j : ℕ) :
    a • iteratedFDeriv ℝ j (valueRhs (e.scaled a)) z =
      (2-a) • iteratedFDeriv ℝ j (valueRhs (e.scaled 1)) z +
        (2*(a-1)) • iteratedFDeriv ℝ j (valueRhs (e.scaled 2)) z :=
  ValueRate.valueRhs_two_point_deriv (symbols e) z hr ha j

theorem valueRhs_cost_scaled {e : Eigen} {K : Set Q} {N : ℕ}
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ A ≥ (0:ℝ), ∀ a : ℝ, 0 < a → a ≤ 1 →
      Products.Derivatives K N (A/a) (valueRhs (e.scaled a)) := by
  obtain ⟨A₁,g₁⟩ := Products.finite_cost hK (fun z hz =>
    ValueRate.rhs_smooth (ValueRate.amplitudeRegular (hr z hz) 1)) N
  obtain ⟨A₂,g₂⟩ := Products.finite_cost hK (fun z hz =>
    ValueRate.rhs_smooth (ValueRate.amplitudeRegular (hr z hz) 2)) N
  refine ⟨2*A₁+2*A₂, add_nonneg (mul_nonneg zero_le_two g₁.pos)
      (mul_nonneg zero_le_two g₂.pos), ?_⟩
  intro a ha hu
  refine ⟨div_nonneg (add_nonneg (mul_nonneg zero_le_two g₁.pos)
      (mul_nonneg zero_le_two g₂.pos)) ha.le,
    (fun z hz => ValueRate.rhs_smooth (ValueRate.amplitudeRegular (hr z hz) a)), ?_⟩
  intro z hz j hj
  have normScale (b r : ℝ) :
      ‖r • iteratedFDeriv ℝ j (valueRhs (e.scaled b)) z‖ =
        |r| * ‖iteratedFDeriv ℝ j (valueRhs (e.scaled b)) z‖ := by
    letI : NormedAddCommGroup Q := inferInstance
    letI : NormedSpace ℝ Q := inferInstance
    letI : NormedAddCommGroup (State × ℝ) := inferInstance
    letI : NormedSpace ℝ (State × ℝ) := inferInstance
    exact (norm_smul r (iteratedFDeriv ℝ j (valueRhs (e.scaled b)) z)).trans
      (by rw [Real.norm_eq_abs])
  have h₁ : |2-a| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |2*(a-1)| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hs := calc
    ‖(2-a) • iteratedFDeriv ℝ j (valueRhs (e.scaled 1)) z +
        (2*(a-1)) • iteratedFDeriv ℝ j (valueRhs (e.scaled 2)) z‖ ≤
        ‖(2-a) • iteratedFDeriv ℝ j (valueRhs (e.scaled 1)) z‖ +
        ‖(2*(a-1)) • iteratedFDeriv ℝ j (valueRhs (e.scaled 2)) z‖ := norm_add_le _ _
    _ ≤ 2*A₁+2*A₂ := by
      rw [normScale 1, normScale 2]
      exact add_le_add
        (mul_le_mul h₁ (g₁.bound z hz j hj) (norm_nonneg _) zero_le_two)
        (mul_le_mul h₂ (g₂.bound z hz j hj) (norm_nonneg _) zero_le_two)
  rw [← valueRhs_two_point_deriv e z (hr z hz) ha.ne' j, normScale a, abs_of_pos ha] at hs
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using hs)

end MHDFourCusp.MHD.PressureWord.Hierarchy
end

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.valueRhs_two_point

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.valueRhs_cost_scaled

#print axioms MHDFourCusp.MHD.PressureWord.Hierarchy.column_test_scaled