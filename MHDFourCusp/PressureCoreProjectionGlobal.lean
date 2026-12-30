import MHDFourCusp.FixedVectorScaleGlobal
import MHDFourCusp.PressureCoreProjection

/-! Optional global identity; the local smoothness theorem is unchanged. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen)

theorem coeff_fixed_global {e : Eigen} {z : Q} {ε : ℝ} (he : ε ≠ 0) :
    (symbols (e.scaled ε)).coeff z = fixed ε ((symbols e).coeff z) := by
  have h (i : Fin 2) : ((symbols (e.scaled ε)).coeff z).Ri i =
      ε • ((symbols e).coeff z).Ri i := by
    rw [Normal.Symbols.coeff_Ri, Normal.Symbols.coeff_Ri, fixed_vector_derivative_global e z he]
    rfl
  have hRi : ((symbols (e.scaled ε)).coeff z).Ri =
      ε • ((symbols e).coeff z).Ri := funext h
  unfold fixed SmallFrozen.scaleCoeff
  dsimp only
  rw [← hRi, ← sigma_fixed e z ε]
  rfl

theorem operator_fixed_global {e : Eigen} {z : Q}
    {ε : ℝ} (he : ε ≠ 0) (v : Grad Q) :
    project (operator (e.scaled ε) z v) =
      base ( (symbols e).coeff z) (fun j => StripNorm.column (v (index j))) +
      ε • positive ((symbols e).coeff z) (fun j => StripNorm.column (v (index j))) +
      ε⁻¹ • bad ((symbols e).coeff z) (fun j => StripNorm.column (v (index j))) := by
  rw [project_apply, operator_apply, extract_assemble, coeff_fixed_global he]
  exact principal_fixed he _ _

theorem projected_decomposition_global {e : Eigen} {z : Q}
    {ε : ℝ} (he : ε ≠ 0) :
    projectedOp (e.scaled ε) z = regularOp e ε z + ε⁻¹ • badOp e z := by
  apply ContinuousLinearMap.ext
  intro v
  have hb : badOp e z v = bad ((symbols e).coeff z) (fun j =>
      StripNorm.column (v (index j))) := badOp_apply e z v
  unfold regularOp projectedOp
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply]
  rw [operator_fixed_global he, operator_fixed_global (by norm_num : (1:ℝ) ≠ 0),
    operator_fixed_global (by norm_num : (2:ℝ) ≠ 0), hb]
  norm_num <;> module

end MHDFourCusp.MHD.PressureWord.CoreProjection
