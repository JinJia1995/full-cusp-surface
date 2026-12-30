import MHDFourCusp.TiltedPhysicalArray
import MHDFourCusp.TiltedFullColumnNorm
import MHDFourCusp.TiltedUnitFineNorms
import MHDFourCusp.TiltedFrozenRoughNorm

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen Chart)

def fullValue (A : Grad Q →L[ℝ] Rows) (l : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) : Rows :=
  A (spatialMask ξ) + l • arrayValue A a (timeMask ξ) (sideMask ξ)

def fullChange (A D : Grad Q →L[ℝ] Rows) (l dl : ℝ)
    (a b : Fin 2 → ℝ) (ξ : Grad Q) : Rows :=
  D (spatialMask ξ) + (l • arrayChange A D a b (timeMask ξ) (sideMask ξ) +
    dl • arrayValue A a (timeMask ξ) (sideMask ξ))

theorem fullValue_bound (A : Grad Q →L[ℝ] Rows) (l : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    ‖fullValue A l a ξ‖ ≤
      (‖A‖ + |l| * (1 + ∑ i, |a i|) * ‖A‖) * ‖ξ‖ := by
  have h := fullColumnValue_le A a (spatialMask ξ) (timeMask ξ) (sideMask ξ) l
    (spatialMask_norm ξ) (singleMask_norm ξ none) (fun i => singleMask_norm ξ (sideIndex i))
  unfold fullValue
  refine h.trans (le_of_eq ?_)
  ring

theorem fullChange_bound (A D : Grad Q →L[ℝ] Rows) (l dl : ℝ)
    (a b : Fin 2 → ℝ) (ξ : Grad Q) :
    ‖fullChange A D l dl a b ξ‖ ≤
      (‖D‖ + |l| * ((1 + ∑ i, |a i|) * ‖D‖ + (∑ i, |b i|) * ‖A‖) +
        |dl| * (1 + ∑ i, |a i|) * ‖A‖) * ‖ξ‖ := by
  have h := fullColumnDerivative_le A D a b (spatialMask ξ) (timeMask ξ) (sideMask ξ) l dl
    (spatialMask_norm ξ) (singleMask_norm ξ none) (fun i => singleMask_norm ξ (sideIndex i))
  unfold fullChange
  refine h.trans (le_of_eq ?_)
  ring

theorem fullValue_line {s : ℝ} {L : ℝ → ℝ} {dL : ℝ} {a : ℝ → Fin 2 → ℝ}
    {b : Fin 2 → ℝ} {O : ℝ → (Grad Q →L[ℝ] Rows)} {D : Grad Q →L[ℝ] Rows}
    (ξ : Grad Q) (hL : HasDerivAt L dL s) (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s)
    (hO : HasDerivAt O D s) :
    HasDerivAt (fun t => fullValue (O t) (L t) (a t) ξ)
      (fullChange (O s) D (L s) dL (a s) b ξ) s :=
  ((ContinuousLinearMap.apply ℝ Rows (spatialMask ξ)).hasFDerivAt.comp_hasDerivAt s hO).add
    (arrayLine (timeMask ξ) (sideMask ξ) hL ha hO)

theorem fullValue_operator (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    fullValue (operator e z) g⁻¹ a ξ = exactTiltedEval e z g a ξ := by
  simp only [fullValue, exactTiltedEval, tiltedColumn, arrayValue]

theorem fullValue_unit_fine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    fine (fullValue (unitOp e z) g⁻¹ a ξ) =
      fine (unitOp e z (spatialMask ξ)) + tiltedUnitFine e z g a (timeMask ξ) (sideMask ξ) := by
  simp only [fullValue, arrayValue, map_add, map_smul, map_sub, map_sum, tiltedUnitFine]

theorem pulledStatePart_geometry (q : Chart) (F : Point → Point) (α : Word) (i : Index)
    (x : Point) (k : Index) : (pulledStatePart q F α i x k).2.1 = 0 := by
  unfold pulledStatePart
  split
  · rfl
  · rw [Frame.πH_apply]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
