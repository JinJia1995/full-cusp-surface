import MHDFourCusp.TiltedFullNormAdapter

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Chart)

theorem residual_fine_fullValue (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (ξ : Grad Q) (hn : ξ normalIndex = 0) (hx : ∀ k, (ξ k).2.1 = 0) :
    fine (fullValue (operator e z) g⁻¹ a ξ) =
      z.2.1.1 • fine (fullValue (unitOp e z) g⁻¹ a ξ) := by
  have hs : spatialMask ξ normalIndex = 0 := by simp [spatialMask, hn]
  have hsg (k : Index) : (spatialMask ξ k).2.1 = 0 := by
    by_cases hk : k = none <;> simp [spatialMask, hk, hx]
  have hsing (j k : Index) : ((Pi.single j (ξ none) : Grad Q) k).2.1 = 0 := by
    by_cases hk : k = j
    · subst k; simpa using hx none
    · simp [Pi.single_eq_of_ne hk]
  have ht : timeMask ξ normalIndex = 0 := by
    apply Pi.single_eq_of_ne
    decide
  have hv (i : Fin 2) : sideMask ξ i normalIndex = 0 := by
    apply Pi.single_eq_of_ne
    fin_cases i <;> decide
  rw [fullValue_operator, fullValue_unit_fine]
  exact exactTiltedEval_fine_factor e z g a ξ hs hsg ht (hsing none) hv
    (fun i => hsing (sideIndex i))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
