import MHDFourCusp.SmallDensity
import MHDFourCusp.SmallFrozenPrincipal
import ActualRows

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp Column Column.Dir

def geometryOnly (j : ℝ) (k : Fin 2 → ℝ) : Col := ⟨j, k, 0, 0⟩

private theorem geometry_scalar (ε : ℝ) (he : ε ≠ 0) (c : Coeff)
    (j : ℝ) (k : Fin 2 → ℝ) :
    (scaleCoeff ε c).s (geometryOnly j k) = c.s (geometryOnly j k) := by
  have hc (i : Fin 2) : (scaleCoeff ε c).C i = c.C i := rfl
  unfold Column.Coeff.s
  have hv : (scaleCoeff ε c).V = ε • c.V := rfl
  have hl (u : State) : (scaleCoeff ε c).ℓ u = ε⁻¹ * c.ℓ u := rfl
  simp only [hc, hv, hl, geometryOnly, Pi.zero_apply, map_zero, Finset.sum_const_zero,
    add_zero, mul_zero, sub_zero, map_smul, smul_eq_mul, inv_mul_cancel_left₀ he]

theorem geometry_row_covariance (ε : ℝ) (he : ε ≠ 0) (c : Coeff)
    (j : Dir (Fin 2) → ℝ) (k : Dir (Fin 2) → Fin 2 → ℝ) :
    let a : Lines := fun ν => geometryOnly (j ν) (k ν)
    let e := StripNorm.rowError c a
    let e' := StripNorm.rowError (scaleCoeff ε c) a
    e'.j = e.j ∧ e'.k = e.k ∧ e'.v = ε • e.v ∧
      e'.compat = ε • e.compat ∧ e'.w = ε • e.w := by
  dsimp only
  have hc (i : Fin 2) : (scaleCoeff ε c).C i = c.C i := rfl
  have hd (u : Dir (Fin 2) → ℝ) : (scaleCoeff ε c).D₀ u = c.D₀ u := rfl
  have ha (x : ℝ) (v : State) : x • ε • v = ε • x • v := smul_comm x ε v
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [StripNorm.rowError, hd, geometry_scalar ε he]
    rfl
  · funext i
    simp only [StripNorm.rowError, hd, geometry_scalar ε he]
    rfl
  · simp only [StripNorm.rowError, geometry_scalar ε he, hc]
    simp only [geometryOnly, scaleCoeff,
      Column.Coeff.along, Pi.zero_apply, map_zero, Finset.sum_const_zero,
      zero_smul, smul_zero, add_zero, sub_zero, zero_add, Pi.smul_apply, ha,
      ← Finset.smul_sum, ← smul_add, ← smul_sub, map_smul]
  · funext i
    simp only [StripNorm.rowError, geometryOnly, scaleCoeff, Pi.zero_apply,
      smul_zero, sub_zero, zero_sub, ha, ← Finset.smul_sum, Pi.smul_apply,
      smul_sub, smul_neg]
  · funext i
    simp only [StripNorm.rowError, geometry_scalar ε he, hc]
    simp only [geometryOnly, scaleCoeff,
      Column.Coeff.along, Pi.zero_apply, map_zero, Finset.sum_const_zero,
      zero_smul, smul_zero, add_zero, sub_zero, zero_add, ha,
      ← Finset.smul_sum, ← smul_add, ← smul_sub, map_smul, Pi.smul_apply]

end MHDFourCusp.MHD.PressureWord.SmallFrozen

#print axioms MHDFourCusp.MHD.PressureWord.SmallFrozen.geometry_row_covariance
