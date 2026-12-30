import MHDFourCusp.TiltedRowTests
import MHDFourCusp.TiltedSquareWeight

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

private theorem metric_at_le (A : LocalEnergy.Form State) {u : State} {L : ℝ}
    (hu : ‖u‖ ≤ L) :
    A u u ≤ ‖A‖ * L^2 := by
  calc
    A u u ≤ ‖A u u‖ := by simpa only [Real.norm_eq_abs] using le_abs_self (A u u)
    _ ≤ ‖A u‖ * ‖u‖ := (A u).le_opNorm u
    _ ≤ (‖A‖ * ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (A.le_opNorm u) (norm_nonneg _)
    _ ≤ ‖A‖ * L^2 := by
      rw [mul_assoc, ← pow_two]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (norm_nonneg A)

theorem frozen_test_square_le (A : LocalEnergy.Form State) (v : TestBlock) :
    Coupling.square A v.1 v.2 ≤ 3 * ‖A‖ * ‖v‖^2 := by
  have h₁ := metric_at_le A (norm_fst_le v)
  have h₂ (i : Fin 2) := metric_at_le A ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))
  unfold Coupling.square
  calc
    A v.1 v.1 + ∑ i, A (v.2 i) (v.2 i) ≤
        ‖A‖ * ‖v‖^2 + ∑ _i : Fin 2, ‖A‖ * ‖v‖^2 :=
      add_le_add h₁ (Finset.sum_le_sum (fun i _ => h₂ i))
    _ = 3 * ‖A‖ * ‖v‖^2 := by simp <;> ring

theorem frozen_cut_squares (A : LocalEnergy.Form State) (f r : TestBlock)
    {m J p F R : ℝ} (hm : 0 < m) (hJ : 0 ≤ J)
    (hf : m ^ (p + 3/10) * ‖f‖ ≤ F)
    (hr : m ^ (p + 3/10) * (Real.sqrt J * ‖r‖) ≤ R) :
    m ^ (2*p + 3/5) * Coupling.square A f.1 f.2 ≤ 3 * ‖A‖ * F^2 ∧
      m ^ (2*p + 8/5) * (J * Coupling.square A r.1 r.2) ≤
        3 * ‖A‖ * (m * R^2) := by
  obtain ⟨h₁,h₂⟩ := tilted_square_weights hm hJ (norm_nonneg f) (norm_nonneg r) hf hr
  have hA : 0 ≤ 3 * ‖A‖ := mul_nonneg (by norm_num) (norm_nonneg A)
  constructor
  · apply (mul_le_mul_of_nonneg_left (frozen_test_square_le A f) (Real.rpow_pos_of_pos hm _).le).trans
    rw [mul_left_comm (m ^ (2*p + 3/5)) (3 * ‖A‖)]
    exact mul_le_mul_of_nonneg_left h₁ hA
  · apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (frozen_test_square_le A r) hJ)
        (Real.rpow_pos_of_pos hm _).le).trans
    rw [mul_left_comm J (3 * ‖A‖), mul_left_comm (m ^ (2*p + 8/5)) (3 * ‖A‖)]
    exact mul_le_mul_of_nonneg_left h₂ hA

end MHDFourCusp.MHD.PressureWord.Recovery.Product
