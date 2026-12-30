import MHDFourCusp.FieldExchangeSum
import MHDFourCusp.FieldCorrection

/-!
# The same interaction correction for the two directions of each branch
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

theorem Shape.reverse_B (h : Shape V q) (hb : b ∈ fields) (i : Family) (a : ℝ) :
    B b (pulse V) (exchange i) (-a) = B b (pulse V) i a := by
  rw [B,B,exchange_others]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [speed_derivative hb,exchange_c,exchange_c,h.project]
  rw [neg_sub_neg,← neg_sub (c b i),neg_div_neg_eq]

theorem Shape.reverse_Q (h : Shape V q) (hb : b ∈ fields) (i : Family) (a : ℝ) :
    Q b (pulse V) (exchange i) (-a) = Q b (pulse V) i a := by
  rw [Q,Q,exchange_genuine i hb,h.reverse_V₂ hb,genuine_derivative hb,
    h.project,h.project_deriv]
  ring

theorem Shape.shift_exchange (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    shift b V q (exchange i) = shift b V q i := by
  have e : label q (exchange i) = -label q i := by
    rw [label,EqualRates.exchange_sign,neg_mul,label]
  have same : weight b (exchange i) = weight b i := by
    rw [weight,weight,EqualRates.exchange_branch]
  simp only [shift,e,same,h.reverse_B hb,h.reverse_Q hb]

theorem Shape.shift_fast (h : Shape V q) (hb : b ∈ fields)
    {i : Family} (hi : i.branch = 1) :
    shift b V q i = shift b V q .rightFast := by
  cases i <;> norm_num [Family.branch] at hi
  · exact h.shift_exchange hb .rightFast
  · rfl

theorem Shape.shift_slow (h : Shape V q) (hb : b ∈ fields)
    {i : Family} (hi : i.branch = -1) :
    shift b V q i = shift b V q .rightSlow := by
  cases i <;> norm_num [Family.branch] at hi
  · exact h.shift_exchange hb .rightSlow
  · rfl

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_B
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_Q
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.shift_exchange
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.shift_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.shift_slow
