import FriedrichsCoefficientOperator
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal InnerProductSpace
noncomputable section

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem coefficientCLM_selfadjoint (B : X → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B μ) {K : ℝ} (hK : ∀ᵐ x ∂μ, ‖B x‖ ≤ K)
    (h : ∀ᵐ x ∂μ, ∀ v w, ⟪B x v, w⟫_ℝ = ⟪v, B x w⟫_ℝ)
    (u v : Lp E 2 μ) :
    ⟪coefficientCLM B hB hK u, v⟫_ℝ = ⟪u, coefficientCLM B hB hK v⟫_ℝ := by
  simp only [coefficientCLM_apply, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coefficientLp_ae B hB hK u, coefficientLp_ae B hB hK v, h]
    with x hx hy h
  rw [hx, hy, h]

theorem coefficientCLM_quadratic_lower (B : X → E →L[ℝ] E)
    (hB : AEStronglyMeasurable B μ) {K c : ℝ} (hK : ∀ᵐ x ∂μ, ‖B x‖ ≤ K)
    (h : ∀ᵐ x ∂μ, ∀ v, c * ‖v‖^2 ≤ ⟪B x v, v⟫_ℝ)
    (u : Lp E 2 μ) :
    c * ‖u‖^2 ≤ ⟪coefficientCLM B hB hK u, u⟫_ℝ := by
  simp only [coefficientCLM_apply, MeasureTheory.L2.inner_def]
  have he : (∫ x, ‖u x‖^2 ∂μ) = ‖u‖^2 := by
    rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => (real_inner_self_eq_norm_sq (u x)).symm)
  rw [← he, ← integral_const_mul]
  apply integral_mono_ae ((Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0) |>.const_mul c)
    (MeasureTheory.L2.integrable_inner _ _)
  filter_upwards [coefficientLp_ae B hB hK u, h] with x hx h
  rw [hx]
  exact h (u x)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A time derivative of a symmetric energy in the Hilbert space itself.
This avoids differentiating a pointwise density under the integral. -/
theorem weighted_energy_hasDerivAt
    {S : ℝ → H →L[ℝ] H} {S' : H →L[ℝ] H} {u : ℝ → H} {u' : H} {t : ℝ}
    (hS : HasDerivAt S S' t) (hu : HasDerivAt u u' t)
    (hsym : ∀ v w, ⟪S t v, w⟫_ℝ = ⟪v, S t w⟫_ℝ) :
    HasDerivAt (fun s => ⟪S s (u s), u s⟫_ℝ)
      (⟪S' (u t), u t⟫_ℝ + 2 * ⟪S t (u t), u'⟫_ℝ) t := by
  have hh := HasDerivAt.inner ℝ (hS.clm_apply hu) hu
  apply hh.congr_deriv
  rw [inner_add_left, hsym u' (u t), real_inner_comm (S t (u t)) u']
  ring

theorem weighted_energy_derivative_bound
    {S : ℝ → H →L[ℝ] H} {S' : H →L[ℝ] H} {u : ℝ → H} {u' : H} {t : ℝ}
    (hS : HasDerivAt S S' t) (hu : HasDerivAt u u' t)
    (hsym : ∀ v w, ⟪S t v, w⟫_ℝ = ⟪v, S t w⟫_ℝ)
    {ρ : ℝ} (hp : |⟪S t (u t), u'⟫_ℝ| ≤ ρ * ‖u t‖^2) :
    deriv (fun s => ⟪S s (u s), u s⟫_ℝ) t ≤ (‖S'‖ + 2*ρ) * ‖u t‖^2 := by
  rw [(weighted_energy_hasDerivAt hS hu hsym).deriv]
  have h₁ : ⟪S' (u t), u t⟫_ℝ ≤ ‖S'‖ * ‖u t‖^2 := calc
    _ ≤ ‖S' (u t)‖ * ‖u t‖ := real_inner_le_norm _ _
    _ ≤ (‖S'‖ * ‖u t‖) * ‖u t‖ :=
      mul_le_mul_of_nonneg_right (S'.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring
  have h₂ := (le_abs_self _).trans hp
  linarith

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.coefficientCLM_selfadjoint
#print axioms Cusp.LocalConstruction.coefficientCLM_quadratic_lower
#print axioms Cusp.LocalConstruction.weighted_energy_derivative_bound
