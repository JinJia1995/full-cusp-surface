import MHDFourCusp.TiltedGeometryRows

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp Column Column.Dir

def residualOnly (v : State) (w : Fin 2 → State) : Col := ⟨0, 0, v, w⟩

private theorem residual_scalar (ε : ℝ) (c : Coeff)
    (v : State) (w : Fin 2 → State) :
    (scaleCoeff ε c).s (residualOnly v w) = ε⁻¹ * c.s (residualOnly v w) := by
  have hl (u : State) : (scaleCoeff ε c).ℓ u = ε⁻¹ * c.ℓ u := rfl
  simp only [Column.Coeff.s, residualOnly, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_sub, hl, mul_neg, scaleCoeff, ContinuousLinearMap.smul_apply, smul_eq_mul]

theorem residual_row_covariance (ε : ℝ) (he : ε ≠ 0) (c : Coeff)
    (v : Dir (Fin 2) → State) (w : Dir (Fin 2) → Fin 2 → State) :
    let a : Lines := fun ν => residualOnly (v ν) (w ν)
    let e := StripNorm.rowError c a
    let e' := StripNorm.rowError (scaleCoeff ε c) a
    e'.j = ε⁻¹ * e.j ∧ e'.k = ε⁻¹ • e.k ∧
      e'.v = e.v ∧ e'.compat = e.compat ∧ e'.w = e.w := by
  dsimp only
  have hc (i : Fin 2) : (scaleCoeff ε c).C i = c.C i := rfl
  have cancel (a : ℝ) (z : State) : (ε⁻¹ * a) • (ε • z) = a • z := by
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [StripNorm.rowError, residual_scalar]
    simp [residualOnly, Column.Coeff.D₀, Column.Coeff.along, scaleCoeff] <;> ring
  · funext i
    simp only [StripNorm.rowError, residual_scalar]
    simp [residualOnly, Column.Coeff.D₀, Column.Coeff.along, Pi.smul_apply,
      smul_eq_mul, scaleCoeff] <;> ring
  · simp only [StripNorm.rowError, residual_scalar, hc]
    simp only [scaleCoeff, residualOnly, Pi.zero_apply, Column.Coeff.along, zero_smul,
      Finset.sum_const_zero, map_zero, add_zero, Pi.smul_apply, cancel]
  · funext i
    simp only [StripNorm.rowError, residualOnly, scaleCoeff, Pi.zero_apply, zero_smul,
      Finset.sum_const_zero, sub_zero]
  · funext i
    simp only [StripNorm.rowError, residual_scalar, hc]
    simp only [scaleCoeff, residualOnly, Pi.zero_apply, Column.Coeff.along,
      zero_smul, Finset.sum_const_zero, sub_zero, ← smul_add, smul_comm c.J ε c.V, cancel]

end MHDFourCusp.MHD.PressureWord.SmallFrozen
#print axioms MHDFourCusp.MHD.PressureWord.SmallFrozen.residual_row_covariance
