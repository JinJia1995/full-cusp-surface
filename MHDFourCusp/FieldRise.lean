import MHDFourCusp.FieldPositive

/-!
# A necessary amount of increase to reverse the sign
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

def rise (V : ℝ → ℝ) (q : ℝ) :=
  ∫ x in Ioi q, max (deriv V x) 0

theorem Shape.variation_identity (h : Shape V q) :
    tail V q = V q + 2*rise V q := by
  have e : (fun x => max (deriv V x) 0) = fun x => (|deriv V x| + deriv V x)/2 := by
    funext x
    rcases le_total (deriv V x) 0 with l|r
    · rw [max_eq_right l,abs_of_nonpos l]; ring
    · rw [max_eq_left r,abs_of_nonneg r]; ring
  rw [rise,e,integral_div,integral_add h.deriv_integrable.abs.integrableOn
    h.deriv_integrable.integrableOn,h.tail_integral,tail]
  ring

theorem Shape.requires_rise (h : Shape V q) (hv : ∀ x, 0 ≤ V x)
    (hs : 0 ≤ sigma V q b₀) : 148/100 * V q < rise V q := by
  by_contra! le
  have ht : tail V q ≤ 396/100*V q := by linarith only [h.variation_identity,le]
  exact not_le_of_gt (h.negative hv ht) hs

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.variation_identity
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.requires_rise
