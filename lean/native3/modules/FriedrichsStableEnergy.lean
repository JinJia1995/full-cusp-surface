import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Order.Filter.AtTopBot.Basic

namespace Cusp.LocalConstruction
open MeasureTheory Filter
open scoped ENNReal

/-- Exact agreement on each fixed core passes the entire nonnegative
energy bound to the patched solution, without differentiating an
integral or assuming uniform tails. -/
theorem lintegral_le_of_eventually_equal
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : ℕ → X → ℝ≥0∞) (g : X → ℝ≥0∞)
    (hf : ∀ n, AEMeasurable (f n) μ)
    (heq : ∀ x, ∀ᶠ n in atTop, f n x = g x)
    {M : ℝ≥0∞} (hb : ∀ n, ∫⁻ x, f n x ∂μ ≤ M) :
    ∫⁻ x, g x ∂μ ≤ M := by
  have hh (x : X) : liminf (fun n => f n x) atTop = g x :=
    (liminf_congr (heq x)).trans (liminf_const (g x))
  calc
    _ = ∫⁻ x, liminf (fun n => f n x) atTop ∂μ := lintegral_congr (fun x => (hh x).symm)
    _ ≤ liminf (fun n => ∫⁻ x, f n x ∂μ) atTop := lintegral_liminf_le' hf
    _ ≤ M := liminf_le_of_frequently_le (Frequently.of_forall hb)

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.lintegral_le_of_eventually_equal
