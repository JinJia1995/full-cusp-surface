import MHDFourCusp.Rest
import MHDFourCusp.Genuine

/-!
# The compression rates of the physical datum

Use the dual eigenrows of the full system and the Fréchet derivative
of the characteristic speed in the normalization of the paper.
-/

set_option autoImplicit false
namespace MHDFourCusp

namespace Family

theorem offset (i : Family) : i.c ^ 2 - 1 = i.branch * i.speed := by
  rw [i.c_sq, speed]
  linarith [i.branch_sq]

theorem offset_ne (i : Family) : i.c ^ 2 - 1 ≠ 0 := by
  rw [offset]
  apply mul_ne_zero _ i.speed_pos.ne'
  rcases i.branch_cases with h|h <;> norm_num [h]

theorem root_slope (i : Family) : 2 * i.c ^ 2 - (1+1+1) = i.branch * d := by
  rw [i.c_sq]
  ring

theorem branch_ne (i : Family) : i.branch ≠ 0 := by
  rcases i.branch_cases with h|h <;> norm_num [h]

theorem speed_mul_d (i : Family) : i.speed * d = 1 + i.c ^ 2 := by
  rw [i.c_sq, speed]
  linarith [d_sq]

end Family

namespace MHD
open scoped ContDiff
noncomputable section

theorem column_rest_v1 (i : Family) : column i rest (v 1) = -i.sign * i.branch := by
  rw [column_v i rest (by decide : (1:Fin 3) ≠ 0), rest_mag0, relSpeed_rest, rho_rest,
    sqSpeed_rest, alfven_rest, rest_mag1, one_mul, one_mul, mul_one,
    div_eq_iff i.offset_ne, i.offset, Family.c]
  rw [← mul_assoc, mul_assoc (-i.sign), ← sq, i.branch_sq]
  ring

theorem column_rest_mag1 (i : Family) : column i rest (mag 1) = i.c ^ 2 - 1 := by
  rw [column_mag i rest (by decide : (1:Fin 3) ≠ 0), sqSpeed_rest, alfven_rest,
    rest_mag1, mul_one, div_eq_iff i.offset_ne]
  linarith [i.dispersion]

theorem column_norm (i : Family) :
    metric rest (column i rest) (column i rest) = 2 * (1 + i.c^2) := by
  rw [metric_blocks]
  simp only [Fin.sum_univ_three,
    column_rest_v1, column_rest_mag1, column_p, rest_p, column_S, column_mag0,
    column_v0, relSpeed_rest, rho_rest,
    column_v i rest (by decide : (2:Fin 3) ≠ 0),
    column_mag i rest (by decide : (2:Fin 3) ≠ 0), rest_mag2, mul_zero]
  have h : (-i.sign * i.branch)^2 = 1 := by rw [mul_pow, neg_sq, i.sign_sq, i.branch_sq, one_mul]
  norm_num [gamma]
  linarith [i.dispersion]

theorem projection_seed (i : Family) :
    magnetosonicRow i rest seed = i.projection := by
  rw [magnetosonicRow_apply, column_norm, metric_blocks, Fin.sum_univ_succ,
    Fin.sum_univ_succ, Family.projection]
  norm_num [seed, Fin.sum_univ_two, gamma]
  ring

def projected (i : Family) (x : ℝ) : ℝ := magnetosonicRow i rest (profile x)

theorem projected_eq (i : Family) (x : ℝ) : projected i x = i.projection * Bump.ψ x := by
  rw [projected, profile, map_smul, projection_seed, smul_eq_mul, mul_comm]

theorem projected_deriv (i : Family) (x : ℝ) :
    deriv (projected i) x = i.projection * deriv Bump.ψ x := by
  rw [funext (projected_eq i)]
  exact (((contDiff_infty_iff_deriv.mp Bump.smooth).1 x).hasDerivAt.const_mul _).deriv

theorem genuine_rest (i : Family) : genuine i rest = i.sign * i.G := by
  rw [genuine_eq i rest_oblique, relSpeed_rest, sqSpeed_rest, sound_rest,
    alfven_rest, tang_rest, i.root_slope, i.offset, gamma, Family.G]
  have hd : 0 < Family.d := by linarith [Family.d_lower]
  have hden := mul_ne_zero (mul_ne_zero i.branch_ne hd.ne') (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) i.c_ne)
  rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hden]
  calc
    _ = (i.speed * Family.d - 1 / 3) * (i.branch * i.speed) := by
      rw [i.speed_mul_d]
      ring
    _ = _ := by
      rw [Family.c]
      field_simp
      ring_nf
      rw [i.sign_sq]
      ring

/-- The off-diagonal entries also occur in the first interaction correction. -/
theorem cross_rest (i j : Family) :
    fderiv ℝ (eigenvalue i) rest (column j rest) = j.c +
      (-(i.c^2 - 1) / 3 + i.c^2 * (2 * j.c^2 - 3)) / (2 * i.c * (2 * i.c^2 - 3)) := by
  have h : (j.c^2 + 1) * 1 / (j.c^2 - 1) = 2 * j.c^2 - 3 := by
    rw [div_eq_iff j.offset_ne]
    linarith only [j.dispersion]
  rw [eigenvalue_cross i j rest_oblique, relSpeed_rest, relSpeed_rest, sqSpeed_rest,
    sqSpeed_rest, sound_rest, alfven_rest, tang_rest, h, gamma]
  ring

end
end MHD
end MHDFourCusp
