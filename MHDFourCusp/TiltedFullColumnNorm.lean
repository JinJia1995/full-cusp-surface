import MHDFourCusp.TiltedArrayPairing
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem fullColumnDerivative_le (A D : X →L[ℝ] Y) (a b : Fin 2 → ℝ)
    (x u : X) (v : Fin 2 → X) (l dl : ℝ) {M : ℝ}
    (hx : ‖x‖ ≤ M) (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖D x + (l • arrayChange A D a b u v + dl • arrayValue A a u v)‖ ≤
      ‖D‖ * M +
       (|l| * ((1 + ∑ i, |a i|) * (‖D‖ * M) + (∑ i, |b i|) * (‖A‖ * M)) +
        |dl| * ((1 + ∑ i, |a i|) * (‖A‖ * M))) :=
  (norm_add_le _ _).trans (add_le_add
    ((D.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg D)))
    (arrayColumnDerivative_le A D a b u v l dl hu hv))

theorem fullColumnValue_le (A : X →L[ℝ] Y) (a : Fin 2 → ℝ)
    (x u : X) (v : Fin 2 → X) (l : ℝ) {M : ℝ}
    (hx : ‖x‖ ≤ M) (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    ‖A x + l • arrayValue A a u v‖ ≤
      ‖A‖ * M + |l| * ((1 + ∑ i, |a i|) * (‖A‖ * M)) := by
  apply (norm_add_le _ _).trans
  rw [norm_smul, Real.norm_eq_abs]
  exact add_le_add
    ((A.le_opNorm x).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg A)))
    (mul_le_mul_of_nonneg_left (arrayValue_le A a u v hu hv) (abs_nonneg l))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
