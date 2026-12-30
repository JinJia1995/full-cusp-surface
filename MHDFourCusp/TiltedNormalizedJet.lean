import MHDFourCusp.HighNearJetsTube
import MHDFourCusp.PressureOperator

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallCoefficient
open Cusp

private theorem tilted_norm_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v w : E} {B a : ℝ} (hv : ‖v‖ ≤ B) (hw : ‖w‖ ≤ B) :
    ‖v + a • w‖ ≤ (1 + |a|) * B := by
  calc
    ‖v + a • w‖ ≤ ‖v‖ + ‖a • w‖ := norm_add_le _ _
    _ = ‖v‖ + |a| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ B + |a| * B := add_le_add hv (mul_le_mul_of_nonneg_left hw (abs_nonneg a))
    _ = (1 + |a|) * B := by ring

theorem Jet.tilted_weak {z : Q} {d : Index → Q} {ε D : ℝ}
    (h : Jet z d ε D) (i : Fin 2) (a : ℝ) :
    ‖(d (sideIndex i)).2.2 + a • (d none).2.2‖ ≤ (1 + |a|) * (D * ε^2) :=
  tilted_norm_aux (h.weak (sideIndex i)) (h.weak none)

theorem Jet.tilted_normalized_weak {z : Q} {d : Index → Q} {ε D : ℝ}
    (h : Jet z d ε D) (he : 0 < ε) (i : Fin 2) (a : ℝ) :
    ‖ε⁻¹ • ((d (sideIndex i)).2.2 + a • (d none).2.2)‖ ≤
      (1 + |a|) * D * ε := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr he)]
  refine (mul_le_mul_of_nonneg_left (h.tilted_weak i a) (inv_nonneg.mpr he.le)).trans ?_
  apply le_of_eq
  field_simp [he.ne']
  <;> ring

end MHDFourCusp.MHD.PressureWord.SmallCoefficient

#print axioms MHDFourCusp.MHD.PressureWord.SmallCoefficient.Jet.tilted_normalized_weak
