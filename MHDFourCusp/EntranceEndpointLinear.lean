import MHDFourCusp.EntranceEndpointNative

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)
open scoped ContDiff

/-- The native part of the tilted endpoint splits at the actual
highest word. The state variation is the established native frozen
linear operator, while the geometry variation is the complementary
jet; no first derivative of the fixed native gradient is taken. -/
theorem endpoint_fixed_native_linear (e : Eigen) (z : Point → Q) (x : Point)
    (ξ : Grad Q) (α : Word) (hα : α ≠ [])
    (hz : ContDiffAt ℝ ∞ z x) (hr : (symbols e).RegularAt (z x)) :
    let E := fun b => forcing e b - operator e b ξ
    let w := jet α z x
    jet α (E ∘ z) x =
      leading e (z x) ξ (Frame.H (Fin 2) State w) +
      fderiv ℝ E (z x) (w - Frame.πH (Fin 2) State w) +
      nonlinear α E z x := by
  intro E w
  let A := ContinuousLinearMap.apply ℝ Rows ξ
  have hF := forcing_smooth hr
  have hO := op_smooth hr
  have hD : ContDiffAt ℝ ∞ (fun b => operator e b ξ) (z x) :=
    A.contDiff.contDiffAt.comp (z x) hO
  have hE : ContDiffAt ℝ ∞ E (z x) := hF.sub hD
  rw [chain hz hE hα]
  have eF : fderiv ℝ E (z x) = (fderiv ℝ (forcing e) (z x)) -
      A.comp (fderiv ℝ (operator e) (z x)) := by
    have ha := (hF.differentiableAt (by simp)).hasFDerivAt
    have hb := A.hasFDerivAt.comp (z x) (hO.differentiableAt (by simp)).hasFDerivAt
    exact (ha.sub hb).fderiv
  have hlin : fderiv ℝ E (z x) (Frame.πH (Fin 2) State w) =
      leading e (z x) ξ (Frame.H (Fin 2) State w) := by
    rw [eF]
    rfl
  have hdecomp : (Frame.πH (Fin 2) State w + (w - Frame.πH (Fin 2) State w)) = w := by abel
  calc
    _ = (fderiv ℝ E (z x)) (Frame.πH (Fin 2) State w + (w - Frame.πH (Fin 2) State w)) +
        nonlinear α E z x := by rw [hdecomp]
    _ = _ := by rw [map_add,hlin]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_fixed_native_linear
