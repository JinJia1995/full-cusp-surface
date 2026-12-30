import MHDFourCusp.FieldDerivatives
import MHDFourCusp.FieldShape

/-!
# Reflection of the initial pressure pulse and of each projected wave
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Parity (reverseState)
open EqualRates (exchange exchange_c exchange_genuine exchange_column)

variable {b q : ℝ} {V : ℝ → ℝ}

theorem Shape.reverse (h : Shape V q) (a : ℝ) :
    pulse V (-a) = reverseState (pulse V a) := by
  rw [Parity.fixed (show ∀ j, pulse V a (v j) = 0 by
    intro j; simp [pulse,Prescribed.pair,Prescribed.acoustic])]
  unfold pulse Prescribed.pair
  simp only [h.even,Pi.zero_apply]

theorem Shape.reverse_slope (h : Shape V q) (a : ℝ) :
    deriv (pulse V) (-a) = -reverseState (deriv (pulse V) a) := by
  have e := (reverseState.hasFDerivAt.comp_hasDerivAt a
    ((h.plane.1.differentiable (by simp) a).hasDerivAt)).deriv
  rw [show (reverseState ∘ pulse V) = fun x => pulse V (-x)
    from funext fun x => (h.reverse x).symm,deriv_comp_neg] at e
  exact neg_eq_iff_eq_neg.mp e

theorem Shape.project (h : Shape V q) (b : ℝ) (i : Family) (a : ℝ) :
    projection b (pulse V) (exchange i) (-a) = projection b (pulse V) i a := by
  have e := row_reverse i (background b) (pulse V a)
  rw [projection,projection,h.reverse,← e,reverse_background]

theorem Shape.project_deriv (h : Shape V q) (b : ℝ) (i : Family) (a : ℝ) :
    deriv (projection b (pulse V) (exchange i)) (-a) =
    -deriv (projection b (pulse V) i) a := by
  have e := deriv_comp_neg (projection b (pulse V) (exchange i)) a
  rw [funext (h.project b i)] at e
  linarith only [e]

theorem Shape.reverse_overlap (h : Shape V q) (b : ℝ) (i j k : Family) (a : ℝ) :
    overlap b (pulse V) (exchange i) (exchange j) (exchange k) (-a) =
    overlap b (pulse V) i j k a := by
  funext t
  have e (u v : ℝ) : -a + (-u - -v)*t = -(a+(u-v)*t) := by ring
  simp only [overlap_eq,exchange_c,e,h.project_deriv,neg_mul_neg]

theorem Shape.reverse_initial (h : Shape V q) (hb : b ∈ fields) (i : Family) (a : ℝ) :
    initialShift b (pulse V) (exchange i) (-a) = -initialShift b (pulse V) i a := by
  rw [initialShift,initialShift,h.reverse,h.reverse_slope,map_neg,row_derivative hb]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_slope
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.project
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.project_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_overlap
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_initial
