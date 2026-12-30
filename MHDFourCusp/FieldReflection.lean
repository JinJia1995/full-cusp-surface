import MHDFourCusp.GeneralParityExchange

/-!
# Reversing velocity and exchanging the fast and slow propagation directions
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

variable {b : ℝ}

theorem reverse_background (b : ℝ) : reverseState (background b) = background b :=
  Parity.fixed (background_v b)

theorem metric_reverse (U W Z : State) :
    metric (reverseState U) (reverseState W) (reverseState Z) = metric U W Z := by
  simp only [metric_blocks,Parity.vel,Parity.press,Parity.magnetic,Parity.entropy,
    Parity.density,neg_mul_neg]

theorem column_reverse (i : Family) (U : State) :
    column (exchange i) (reverseState U) = reverseState (column i U) := by
  rw [exchange_column]
  rfl

theorem row_reverse (i : Family) (U Z : State) :
    magnetosonicRow (exchange i) (reverseState U) (reverseState Z) =
      magnetosonicRow i U Z := by
  rw [magnetosonicRow_apply,magnetosonicRow_apply,column_reverse,metric_reverse,metric_reverse]

theorem speed_reverse (i : Family) (U : State) :
    eigenvalue (exchange i) (reverseState U) = -eigenvalue i U := by
  rw [eigenvalue,Parity.vel,EqualRates.exchange_speed]
  change -U (v 0) + -relSpeed i U = -(U (v 0) + relSpeed i U)
  ring

/-- The signed derivative changes sign under simultaneous reversal of
the background and direction. -/
theorem reverse_derivative {f g : State → ℝ} {U : State}
    (hg : DifferentiableAt ℝ g (reverseState U))
    (eq : (g ∘ reverseState) =ᶠ[𝓝 U] fun x => -f x) (Z : State) :
    fderiv ℝ g (reverseState U) (reverseState Z) = -fderiv ℝ f U Z := by
  have e := eq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp U hg reverseState.differentiableAt,
    reverseState.fderiv,fderiv_neg] at e
  exact congrArg (fun L : State →L[ℝ] ℝ => L Z) e

theorem reverse_genuine (i : Family) {U : State} (hu : U ∈ oblique) :
    genuine (exchange i) (reverseState U) = -genuine i U := by
  have hv : reverseState U ∈ oblique := hu
  rw [genuine,genuine,column_reverse]
  exact reverse_derivative ((eigenvalue_smooth _ hv).differentiableAt (by simp))
    (Eventually.of_forall (speed_reverse i)) _

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.reverse_background
#print axioms MHDFourCusp.MHD.General.SingleBump.metric_reverse
#print axioms MHDFourCusp.MHD.General.SingleBump.column_reverse
#print axioms MHDFourCusp.MHD.General.SingleBump.row_reverse
#print axioms MHDFourCusp.MHD.General.SingleBump.speed_reverse
#print axioms MHDFourCusp.MHD.General.SingleBump.reverse_derivative
#print axioms MHDFourCusp.MHD.General.SingleBump.reverse_genuine
