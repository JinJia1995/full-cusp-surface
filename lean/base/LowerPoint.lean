import LowerWord

/-!
# One majorant for the regular terms

The exterior constant is used only on the term multiplied by J.
It cannot enter the coefficient in front of the central source.
-/
namespace Cusp.StripNorm

theorem combine_j {μ J χ C D x r v p q X : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hj : 0 ≤ J) (hJ : J ≤ 1) (hc : χ^2 ≤ 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hp : |p| ≤ C * x * (x + Real.sqrt r + Real.sqrt v))
    (hq : q ≤ X + J * (D * x * (x + Real.sqrt r))) :
    q + χ^2 * (J * p) ≤ X + jMajor μ (C+D) (J*x^2) r (J*v) := by
  let Y := x + Real.sqrt r + Real.sqrt v
  have hy : 0 ≤ Y := by unfold Y; positivity
  have hp' : χ^2 * (J*p) ≤ J * (C*x*Y) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg χ), abs_mul, abs_of_nonneg hj]
    exact (mul_le_of_le_one_left (mul_nonneg hj (abs_nonneg _)) hc).trans
      (mul_le_mul_of_nonneg_left hp hj)
  have hd : J * (D * x * (x + Real.sqrt r)) ≤ J * (D*x*Y) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (mul_nonneg hD hx)) hj
  have hm := j_major (χ := 1) (p := (C+D)*x*Y) hμ h1 hj hJ (by norm_num)
    (add_nonneg hC hD) hx hr hv (le_of_eq (abs_of_nonneg
      (mul_nonneg (mul_nonneg (add_nonneg hC hD) hx) hy)))
  rw [one_pow,one_mul] at hm
  refine (add_le_add (hq.trans (add_le_add le_rfl hd)) hp').trans ?_
  rw [add_assoc, add_comm (J * (D*x*Y)), ← mul_add, ← add_mul, ← add_mul]
  exact add_le_add le_rfl ((le_abs_self _).trans hm)

end Cusp.StripNorm
