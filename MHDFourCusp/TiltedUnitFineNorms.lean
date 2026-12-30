import MHDFourCusp.TiltedFrozenFineNorm

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)

/-- One bound for the normalized unit fine block and its first derivative.
The amplitude factor of the physical fine column is not included here. -/
theorem tilted_unit_fine_norms (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (u : Grad Q) (v : Fin 2 → Grad Q)
    {s dl M : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s)
    (hu : ‖u‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ M) :
    let A := unitOp e (Z s)
    let D := fderiv ℝ (unitOp e) (Z s) w
    let L := (g s)⁻¹
    let P := 1 + ∑ i, |a s i|
    let Qb := ∑ i, |b i|
    ‖tiltedUnitFine e (Z s) (g s) (a s) u v‖ ≤ ‖fine‖ * (|L| * (P * (‖A‖ * M))) ∧
    ∃ dF : Block, HasDerivAt (fun t => tiltedUnitFine e (Z t) (g t) (a t) u v) dF s ∧
      ‖dF‖ ≤ ‖fine‖ *
        (|L| * (P * (‖D‖ * M) + Qb * (‖A‖ * M)) + |dl| * (P * (‖A‖ * M))) := by
  dsimp only
  constructor
  · have he : tiltedUnitFine e (Z s) (g s) (a s) u v =
        fine ((g s)⁻¹ • arrayValue (unitOp e (Z s)) (a s) u v) := by
      simp only [tiltedUnitFine, arrayValue, map_smul, map_sub, map_sum]
    rw [he]
    apply (fine.le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg fine)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (arrayValue_le _ _ _ _ hu hv) (abs_nonneg _)
  · refine ⟨_, tiltedUnitFine_line_of_chart e Z g a u v hZ hr hg ha, ?_⟩
    apply (fine.le_opNorm _).trans
    exact mul_le_mul_of_nonneg_left
      (arrayColumnDerivative_le _ _ _ _ u v (g s)⁻¹ dl hu hv) (norm_nonneg fine)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
