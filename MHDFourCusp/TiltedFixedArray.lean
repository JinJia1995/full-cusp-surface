import MHDFourCusp.TiltedCompactOperator
import MHDFourCusp.TiltedSingletonFine

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The three product-rule contributions for a fixed input array, after evaluating
the coefficient and its derivative on each input column. -/
theorem tilted_fixed_array_derivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s l dl : ℝ} {L : ℝ → ℝ} {a : ℝ → Fin 2 → ℝ} {da : Fin 2 → ℝ}
    {U : ℝ → E} {V : Fin 2 → ℝ → E} {dU : E} {dV : Fin 2 → E}
    (hl : HasDerivAt L dl s) (hlv : L s = l)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (da i) s)
    (hu : HasDerivAt U dU s) (hv : ∀ i, HasDerivAt (V i) (dV i) s) :
    HasDerivAt (fun t => L t • (U t - ∑ i, a t i • V i t))
      (l • (dU - ∑ i, (a s i • dV i + da i • V i s)) +
        dl • (U s - ∑ i, a s i • V i s)) s := by
  have hS : HasDerivAt (fun t => ∑ i, a t i • V i t)
      (∑ i, (a s i • dV i + da i • V i s)) s := by
    exact HasDerivAt.sum fun i _ => (ha i).smul (hv i)
  simpa only [hlv] using hl.smul (hu.sub hS)

/-- Explicit norm estimate for the same linear combination with fixed inputs. -/
theorem fixed_array_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin 2 → ℝ) (u : E) (v : Fin 2 → E) {A : ℝ}
    (hu : ‖u‖ ≤ A) (hv : ∀ i, ‖v i‖ ≤ A) :
    ‖u - ∑ i, a i • v i‖ ≤ (1 + ∑ i, |a i|) * A := by
  calc
    _ ≤ ‖u‖ + ‖∑ i, a i • v i‖ := norm_sub_le _ _
    _ ≤ A + ∑ i, |a i| * A := add_le_add hu <|
      (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hv i) (abs_nonneg _)
    _ = _ := by rw [add_mul, one_mul, Finset.sum_mul]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
