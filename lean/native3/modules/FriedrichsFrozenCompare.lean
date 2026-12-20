import FriedrichsLpCoefficient

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped NNReal

variable {X E : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}

/-- The L² difference falls on the states, with only a pointwise bound
on the second trajectory's gradient. The reference state need not be L². -/
theorem coefficientLp_diff_state_bound
    (A : E → E →L[ℝ] E) {L : ℝ≥0} (hL : LipschitzWith L A)
    (V W : X → E) (d g : Lp E 2 μ)
    (hd : (⇑d : X → E) =ᵐ[μ] fun x => V x - W x)
    {B M : ℝ} (hg : ∀ᵐ x ∂μ, ‖g x‖ ≤ M)
    (hA : AEStronglyMeasurable (fun x => A (V x) - A (W x)) μ)
    (hB : ∀ᵐ x ∂μ, ‖A (V x) - A (W x)‖ ≤ B) :
    ‖coefficientLp (fun x => A (V x) - A (W x)) hA hB g‖ ≤ ((L : ℝ) * M) * ‖d‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [coefficientLp_ae (fun x => A (V x) - A (W x)) hA hB g, hd, hg] with x hx hdx hgx
  rw [hx]
  calc
    _ ≤ ‖A (V x) - A (W x)‖ * ‖g x‖ := (A (V x) - A (W x)).le_opNorm _
    _ ≤ ((L : ℝ) * ‖V x - W x‖) * ‖g x‖ :=
      mul_le_mul_of_nonneg_right ((lipschitzWith_iff_norm_sub_le.mp hL) _ _) (norm_nonneg _)
    _ ≤ ((L : ℝ) * ‖V x - W x‖) * M :=
      mul_le_mul_of_nonneg_left hgx (mul_nonneg L.2 (norm_nonneg _))
    _ = _ := by rw [hdx]; ring

variable {H I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [Fintype I]

/-- Residual of an actual mollified evolution with the smoothed coefficient
retained on the left. The background derivatives are not mollified. -/
theorem frozen_transport_defect
    (J : H →L[ℝ] H) (A : I → H →L[ℝ] H) (g q b : I → H)
    (u' : H) (h : u' = -J (∑ j, A j (q j + b j))) :
    u' + ∑ j, A j (g j + b j) =
      (∑ j, A j (q j + b j)) - J (∑ j, A j (q j + b j)) +
        ∑ j, A j (g j - q j) := by
  classical
  rw [h]
  have he : (∑ j, A j (g j + b j)) =
      (∑ j, A j (q j + b j)) + ∑ j, A j (g j - q j) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by simp only [map_add, map_sub]; abel)
  rw [he]
  abel

theorem frozen_transport_difference
    (A B : I → H →L[ℝ] H) (g q : I → H) (s t e₁ e₂ : H)
    (h₁ : s + ∑ j, A j (g j) = e₁) (h₂ : t + ∑ j, B j (q j) = e₂) :
    s - t = -(∑ j, A j (g j - q j)) + (e₁ - e₂ + ∑ j, (B j - A j) (q j)) := by
  classical
  have hs := eq_sub_of_add_eq h₁
  have ht := eq_sub_of_add_eq h₂
  rw [hs, ht]
  simp only [map_sub, ContinuousLinearMap.sub_apply, Finset.sum_sub_distrib]
  abel

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coefficientLp_diff_state_bound
#print axioms Cusp.LocalConstruction.frozen_transport_defect
#print axioms Cusp.LocalConstruction.frozen_transport_difference
