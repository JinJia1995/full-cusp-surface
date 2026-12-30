import MHDFourCusp.TiltedResidualRows
import MHDFourCusp.TiltedSingletonFine

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)
open SmallFrozen (scaleQ scaleCoeff)
local notation "B" => PressureRows.Bundle
local notation "K" => PressureRows.Slopes

def scaleBlock (a b : ℝ) : Block →L[ℝ] Block :=
  let tail := ContinuousLinearMap.snd ℝ State (B × K)
  (a • ContinuousLinearMap.fst ℝ State (B × K)).prod
    (((a • ContinuousLinearMap.fst ℝ B K).comp tail).prod
      ((b • ContinuousLinearMap.snd ℝ B K).comp tail))

def scaleRows (a b : ℝ) : Rows →L[ℝ] Rows :=
  let tail := ContinuousLinearMap.snd ℝ ℝ (Block × Block)
  (b • ContinuousLinearMap.fst ℝ ℝ (Block × Block)).prod
    (((scaleBlock a b).comp (ContinuousLinearMap.fst ℝ Block Block |>.comp tail)).prod
      ((scaleBlock a b).comp (ContinuousLinearMap.snd ℝ Block Block |>.comp tail)))


def geometryInput (u : Grad Q) : Grad Q := fun j => ((u j).1, (u j).2.1, 0)

def residualInput (u : Grad Q) : Grad Q := fun j => (0, 0, (u j).2.2)

theorem operator_geometry_scale (e : Eigen) (z : Q) (ε : ℝ)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt z) (u : Grad Q) :
    operator (e.scaled ε) (scaleQ ε z) (geometryInput u) =
      scaleRows ε 1 (operator e z (geometryInput u)) := by
  simp only [operator_apply, SmallFrozen.coeff_scale he hr]
  have ha : (fun j => StripNorm.column (geometryInput u (index j))) =
      (fun j => SmallFrozen.geometryOnly ((u (index j)).2.1.1) ((u (index j)).2.1.2)) := rfl
  rw [ha]
  obtain ⟨hj,hk,hv,hc,hw⟩ := SmallFrozen.geometry_row_covariance ε he ((symbols e).coeff z)
    (fun j => (u (index j)).2.1.1) (fun j => (u (index j)).2.1.2)
  simp [assemble, scaleRows, scaleBlock, hj, hk, hv, hc, hw]

theorem operator_residual_scale (e : Eigen) (z : Q) (ε : ℝ)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt z) (u : Grad Q) :
    operator (e.scaled ε) (scaleQ ε z) (residualInput u) =
      scaleRows 1 ε⁻¹ (operator e z (residualInput u)) := by
  simp only [operator_apply, SmallFrozen.coeff_scale he hr]
  have ha : (fun j => StripNorm.column (residualInput u (index j))) =
      (fun j => SmallFrozen.residualOnly ((u (index j)).2.2.1) ((u (index j)).2.2.2)) := rfl
  rw [ha]
  obtain ⟨hj,hk,hv,hc,hw⟩ := SmallFrozen.residual_row_covariance ε he ((symbols e).coeff z)
    (fun j => (u (index j)).2.2.1) (fun j => (u (index j)).2.2.2)
  simp [assemble, scaleRows, scaleBlock, hj, hk, hv, hc, hw, smul_eq_mul]

theorem tilted_scale_of_columns (e : Eigen) (z : Q) (ε g a₀ b₀ : ℝ)
    (a : Fin 2 → ℝ) (u : Grad Q) (v : Fin 2 → Grad Q)
    (hu : operator (e.scaled ε) (scaleQ ε z) u = scaleRows a₀ b₀ (operator e z u))
    (hv : ∀ j, operator (e.scaled ε) (scaleQ ε z) (v j) =
      scaleRows a₀ b₀ (operator e z (v j))) :
    tiltedColumn (e.scaled ε) (scaleQ ε z) g a u v =
      scaleRows a₀ b₀ (tiltedColumn e z g a u v) := by
  simp only [tiltedColumn, hu, hv, map_smul, map_sub, map_sum]

theorem tilted_scale_line (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (ε a₀ b₀ : ℝ) (u : Grad Q) (v : Fin 2 → Grad Q) {s : ℝ} {d : Rows}
    (hu : ∀ t, operator (e.scaled ε) (scaleQ ε (Z t)) u = scaleRows a₀ b₀ (operator e (Z t) u))
    (hv : ∀ t j, operator (e.scaled ε) (scaleQ ε (Z t)) (v j) =
      scaleRows a₀ b₀ (operator e (Z t) (v j)))
    (h : HasDerivAt (fun t => tiltedColumn e (Z t) (g t) (a t) u v) d s) :
    HasDerivAt (fun t => tiltedColumn (e.scaled ε) (scaleQ ε (Z t)) (g t) (a t) u v)
      (scaleRows a₀ b₀ d) s := by
  refine ((scaleRows a₀ b₀).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun t => tilted_scale_of_columns e (Z t) ε (g t) a₀ b₀
    (a t) u v (hu t) (hv t)


/-- Geometry coefficients commute with differentiation along a tilted
line; the inputs in the two columns are projected exactly once. -/
theorem tilted_geometry_line (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (ε : ℝ) (he : ε ≠ 0) (hr : ∀ t, (symbols e).RegularAt (Z t))
    (u : Grad Q) (v : Fin 2 → Grad Q) {s : ℝ} {d : Rows}
    (h : HasDerivAt (fun t => tiltedColumn e (Z t) (g t) (a t)
      (geometryInput u) (fun j => geometryInput (v j))) d s) :
    HasDerivAt (fun t => tiltedColumn (e.scaled ε) (scaleQ ε (Z t)) (g t) (a t)
      (geometryInput u) (fun j => geometryInput (v j))) (scaleRows ε 1 d) s :=
  tilted_scale_line e Z g a ε ε 1 _ _
    (fun t => operator_geometry_scale e (Z t) ε he (hr t) u)
    (fun t j => operator_geometry_scale e (Z t) ε he (hr t) (v j)) h

/-- In the residual time column the raw scalar outputs must retain
inverse-amplitude scaling before the frozen projections. -/
theorem tilted_residual_line (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (ε : ℝ) (he : ε ≠ 0) (hr : ∀ t, (symbols e).RegularAt (Z t))
    (u : Grad Q) (v : Fin 2 → Grad Q) {s : ℝ} {d : Rows}
    (h : HasDerivAt (fun t => tiltedColumn e (Z t) (g t) (a t)
      (residualInput u) (fun j => residualInput (v j))) d s) :
    HasDerivAt (fun t => tiltedColumn (e.scaled ε) (scaleQ ε (Z t)) (g t) (a t)
      (residualInput u) (fun j => residualInput (v j))) (scaleRows 1 ε⁻¹ d) s :=
  tilted_scale_line e Z g a ε 1 ε⁻¹ _ _
    (fun t => operator_residual_scale e (Z t) ε he (hr t) u)
    (fun t j => operator_residual_scale e (Z t) ε he (hr t) (v j)) h

end MHDFourCusp.MHD.PressureWord.Recovery.Product
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.operator_geometry_scale
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.operator_residual_scale
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tilted_scale_line
