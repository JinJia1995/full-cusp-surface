import MHDFourCusp.FieldReflection
import MHDFourCusp.GeneralCoefficients

/-!
# Differentiating the reflection identities at rest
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

open PlaneEquations (speedDerivative pair)
variable {b : ℝ}

theorem speed_derivative (hb : b ∈ fields) (i j : Family) :
    speedDerivative (exchange i) (background b) (exchange j) =
    -speedDerivative i (background b) j := by
  have hd : DifferentiableAt ℝ (eigenvalue (exchange i)) (reverseState (background b)) := by
    rw [reverse_background]
    exact (eigenvalue_smooth _ (background_oblique hb)).differentiableAt (by simp)
  have e := reverse_derivative (f := eigenvalue i) hd
    (Eventually.of_forall (speed_reverse i)) (column j (background b))
  rw [reverse_background,exchange_column] at e
  exact e

theorem genuine_derivative (hb : b ∈ fields) (i : Family) :
    fderiv ℝ (genuine (exchange i)) (background b) (column (exchange i) (background b)) =
    -fderiv ℝ (genuine i) (background b) (column i (background b)) := by
  have hd : DifferentiableAt ℝ (genuine (exchange i)) (reverseState (background b)) := by
    rw [reverse_background]
    exact (PlaneEquations.speedDerivative_smooth (exchange i) (exchange i)
      (background_oblique hb)).differentiableAt (by simp)
  have eq : (genuine (exchange i) ∘ reverseState) =ᶠ[𝓝 (background b)] fun U => -genuine i U := by
    filter_upwards [oblique_open.mem_nhds (background_oblique hb)] with U hU
    exact reverse_genuine i hU
  have e := reverse_derivative hd eq (column i (background b))
  rwa [reverse_background,exchange_column] at e

theorem row_derivative (hb : b ∈ fields) (i : Family) (W Z : State) :
    fderiv ℝ (magnetosonicRow (exchange i)) (background b) (reverseState W) (reverseState Z) =
    fderiv ℝ (magnetosonicRow i) (background b) W Z := by
  let ev (X : State) := ContinuousLinearMap.apply ℝ ℝ X
  have hd : DifferentiableAt ℝ (magnetosonicRow (exchange i)) (reverseState (background b)) := by
    rw [reverse_background]
    exact (magnetosonicRow_smooth _ (background_oblique hb)).differentiableAt (by simp)
  have eq : (ev (reverseState Z)) ∘ (magnetosonicRow (exchange i) ∘ reverseState) =
      (ev Z) ∘ magnetosonicRow i := funext fun U => row_reverse i U Z
  have e := congrArg (fun f : State → ℝ => fderiv ℝ f (background b) W) eq
  dsimp only at e
  rw [fderiv_comp _ (ev _).differentiableAt (hd.comp _ reverseState.differentiableAt),
    fderiv_comp _ hd reverseState.differentiableAt,
    fderiv_comp _ (ev _).differentiableAt
      ((magnetosonicRow_smooth i (background_oblique hb)).differentiableAt (by simp)),
    (ev _).fderiv,(ev _).fderiv,reverseState.fderiv,reverse_background] at e
  exact e

theorem pair_reverse (hb : b ∈ fields) (i j k : Family) :
    pair (exchange i) (background b) (exchange j) (exchange k) =
    -pair i (background b) j k := by
  rw [PlaneEquations.pair_apply,PlaneEquations.pair_apply,← c,← c,← c,← c,
    exchange_c,exchange_c,← exchange_column,← exchange_column,
    row_derivative hb,row_derivative hb]
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.speed_derivative
#print axioms MHDFourCusp.MHD.General.SingleBump.genuine_derivative
#print axioms MHDFourCusp.MHD.General.SingleBump.row_derivative
#print axioms MHDFourCusp.MHD.General.SingleBump.pair_reverse
