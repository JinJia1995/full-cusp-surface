import MHDFourCusp.TiltedSpatialSquares

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)

def spatialMask (ξ : Grad Q) : Grad Q := fun j => if j = none then 0 else ξ j
def timeMask (ξ : Grad Q) : Grad Q := Pi.single none (ξ none)
def sideMask (ξ : Grad Q) (i : Fin 2) : Grad Q := Pi.single (sideIndex i) (ξ none)

def physicalTiltedArray (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) : Grad Q :=
  spatialMask ξ + g⁻¹ • (timeMask ξ - ∑ i, a i • sideMask ξ i)

def exactTiltedEval (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) : Rows :=
  operator e z (spatialMask ξ) +
    tiltedColumn e z g a (timeMask ξ) (sideMask ξ)

theorem exactTiltedEval_eq (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (ξ : Grad Q) :
    exactTiltedEval e z g a ξ = operator e z (physicalTiltedArray g a ξ) := by
  simp only [exactTiltedEval, physicalTiltedArray, tiltedColumn, map_add, map_smul, map_sub, map_sum]

theorem exactTiltedEval_zero_time (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (ξ : Grad Q) (h : ξ none = 0) : exactTiltedEval e z g a ξ = operator e z ξ := by
  have hs : spatialMask ξ = ξ := by
    funext j
    by_cases hj : j = none
    · subst j; simp [spatialMask, h]
    · simp [spatialMask, hj]
  simp [exactTiltedEval, hs, tiltedColumn, timeMask, sideMask, h]

theorem spatialMask_norm (ξ : Grad Q) : ‖spatialMask ξ‖ ≤ ‖ξ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2
  intro j
  by_cases hj : j = none
  · simp [spatialMask, hj]
  · simpa [spatialMask, hj] using norm_le_pi_norm ξ j

theorem singleMask_norm (ξ : Grad Q) (k : Index) : ‖(Pi.single k (ξ none) : Grad Q)‖ ≤ ‖ξ‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg ξ)).2
  intro j
  by_cases hj : j = k
  · subst j
    simpa using norm_le_pi_norm ξ none
  · simp [Pi.single_eq_of_ne hj]

theorem exactTiltedEval_line (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ)
    (a : ℝ → Fin 2 → ℝ) (ξ : Grad Q) {s dl : ℝ} {b : Fin 2 → ℝ} {w : Q}
    (hZ : HasDerivAt Z w s) (hr : (symbols e).RegularAt (Z s))
    (hg : HasDerivAt (fun t => (g t)⁻¹) dl s)
    (ha : ∀ i, HasDerivAt (fun t => a t i) (b i) s) :
    let O := operator e (Z s)
    let D := fderiv ℝ (operator e) (Z s) w
    HasDerivAt (fun t => exactTiltedEval e (Z t) (g t) (a t) ξ)
      (D (spatialMask ξ) + ((g s)⁻¹ • arrayChange O D (a s) b (timeMask ξ) (sideMask ξ) +
        dl • arrayValue O (a s) (timeMask ξ) (sideMask ξ))) s := by
  have hd := ((op_smooth hr).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hZ
  exact ((ContinuousLinearMap.apply ℝ Rows (spatialMask ξ)).hasFDerivAt.comp_hasDerivAt s hd).add
    (tiltedColumn_line_of_chart e Z g a (timeMask ξ) (sideMask ξ) hZ hr hg ha)

theorem exactTiltedEval_fine_factor (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (ξ : Grad Q) (hs : spatialMask ξ normalIndex = 0) (hsg : ∀ k, (spatialMask ξ k).2.1 = 0)
    (ht : timeMask ξ normalIndex = 0) (htg : ∀ k, (timeMask ξ k).2.1 = 0)
    (hv : ∀ i, sideMask ξ i normalIndex = 0) (hvg : ∀ i k, (sideMask ξ i k).2.1 = 0) :
    fine (exactTiltedEval e z g a ξ) = z.2.1.1 •
      (fine (unitOp e z (spatialMask ξ)) + tiltedUnitFine e z g a (timeMask ξ) (sideMask ξ)) := by
  rw [exactTiltedEval, map_add, spacing_identity e z _ hs hsg,
    tilted_fine_factor e z g a _ _ ht htg hv hvg, smul_add]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
