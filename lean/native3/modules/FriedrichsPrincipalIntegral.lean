import FriedrichsFluxIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace Cusp.LocalConstruction

open MeasureTheory Set
open scoped InnerProductSpace

variable {X E : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem principal_pair_integral_bound (T : ℝ → X ≃ᵐ X)
    (hT : ∀ t, MeasurePreserving (T t) μ μ)
    (hTm : Measurable (fun p : X × ℝ => T p.2 p.1))
    (W W' : X → E) (C C' : X → E →L[ℝ] E)
    (hW : ∀ x t, HasDerivAt (fun s => W (T s x)) (W' (T t x)) t)
    (hC : ∀ x t, HasDerivAt (fun s => C (T s x)) (C' (T t x)) t)
    (hSym : ∀ x u v, ⟪C x u, v⟫_ℝ = ⟪u, C x v⟫_ℝ)
    (hf : Integrable (fun x => ⟪W x, C x (W x)⟫_ℝ) μ)
    (h₁ : Integrable (fun x => ⟪W x, C x (W' x)⟫_ℝ) μ)
    (h₂ : Integrable (fun x => ⟪W x, C' x (W x)⟫_ℝ) μ)
    (hgM : Measurable (fun x => 2 * ⟪W x, C x (W' x)⟫_ℝ + ⟪W x, C' x (W x)⟫_ℝ))
    (hc : ∀ x, Continuous (fun t => 2 * ⟪W (T t x), C (T t x) (W' (T t x))⟫_ℝ +
      ⟪W (T t x), C' (T t x) (W (T t x))⟫_ℝ))
    {D : ℝ} (hD : ∀ᵐ x ∂μ, ‖C' x‖ ≤ D)
    (hu : Integrable (fun x => ‖W x‖ ^ 2) μ) :
    |∫ x, ⟪W x, C x (W' x)⟫_ℝ ∂μ| ≤ D / 2 * ∫ x, ‖W x‖ ^ 2 ∂μ := by
  have hd (x : X) (t : ℝ) : HasDerivAt (fun s => ⟪W (T s x), C (T s x) (W (T s x))⟫_ℝ)
      (2 * ⟪W (T t x), C (T t x) (W' (T t x))⟫_ℝ +
        ⟪W (T t x), C' (T t x) (W (T t x))⟫_ℝ) t := by
    have hprod := HasDerivAt.inner ℝ (hW x t) ((hC x t).clm_apply (hW x t))
    let y := T t x
    have hEq : ⟪W y, C' y (W y) + C y (W' y)⟫_ℝ + ⟪W' y, C y (W y)⟫_ℝ =
        2 * ⟪W y, C y (W' y)⟫_ℝ + ⟪W y, C' y (W y)⟫_ℝ := by
      rw [inner_add_right, real_inner_comm (C y (W y)) (W' y), hSym y (W y) (W' y)]
      ring
    exact (show _ from hEq ▸ hprod)
  have h := integral_directional_eq_zero T hT hTm _ _ hf ((h₁.const_mul 2).add h₂) hgM hc hd
  simp only [Pi.add_apply] at h
  rw [integral_add (h₁.const_mul 2) h₂, integral_const_mul] at h
  have he : (∫ x, ⟪W x, C x (W' x)⟫_ℝ ∂μ) =
      -(∫ x, ⟪W x, C' x (W x)⟫_ℝ ∂μ) / 2 := by linarith
  have hb : |∫ x, ⟪W x, C' x (W x)⟫_ℝ ∂μ| ≤ D * ∫ x, ‖W x‖ ^ 2 ∂μ := by
    rw [← Real.norm_eq_abs, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hu.const_mul D)
    filter_upwards [hD] with x hx
    change ‖⟪W x, C' x (W x)⟫_ℝ‖ ≤ D * ‖W x‖ ^ 2
    rw [Real.norm_eq_abs]
    calc
      _ ≤ ‖W x‖ * ‖C' x (W x)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖W x‖ * (D * ‖W x‖) := mul_le_mul_of_nonneg_left
        (((C' x).le_opNorm (W x)).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _)))
        (norm_nonneg _)
      _ = _ := by ring
  rw [he, abs_div, abs_neg, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  exact (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.principal_pair_integral_bound
