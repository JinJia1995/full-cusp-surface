import MHDFourCusp.Bump
import MHDFourCusp.Family

/-!
# Compression factors and spacelike separation

Clear the two positive rates before comparing the scaled events.
The remaining inequalities lie in ℚ(√5).
-/

namespace MHDFourCusp.Family
noncomputable section

def G (i : Family) : ℝ := (3 * i.speed - 1 / (3 * d)) / 2

def projection (i : Family) : ℝ := (1 + i.c / 10) / (2 * (1 + i.c ^ 2))

def A : Family → ℝ
  | leftFast => (161 * d - 33) / 1200
  | leftSlow => (179 * d - 53) / 1200
  | rightSlow => (161 * d + 33) / 1200
  | rightFast => (179 * d + 53) / 1200

theorem factor (i : Family) : i.G * i.projection = i.A := by
  have hd : 0 < d := by linarith [d_lower]
  have hp : 0 < 1 + i.c ^ 2 := by positivity
  have h3 : d ^ 3 = 5 * d := by rw [pow_succ, d_sq]
  have h4 : d ^ 4 = 25 := by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, d_sq]; norm_num
  unfold G projection
  field_simp
  cases i <;> simp only [A, c, speed, branch, sign] <;> ring_nf <;>
    simp only [h4, h3, d_sq] <;> ring

theorem A_pos (i : Family) : 0 < i.A := by
  cases i <;> unfold A <;> linarith [d_lower, d_upper]

theorem A_strict {i j : Family} (h : i.index < j.index) : i.A < j.A := by
  cases i <;> cases j <;> norm_num [index, A] at h ⊢ <;>
    linarith [d_lower, d_upper]

theorem margin {i j : Family} (h : i.index < j.index) :
    2 * (j.A - i.A) < j.c * i.A - i.c * j.A := by
  cases i <;> cases j <;> norm_num [index, A, c, speed, sign, branch] at h ⊢ <;>
    linarith [d_lower, d_upper, d_sq]

def k (i : Family) : ℝ := Bump.m * i.A
def τ (i : Family) : ℝ := 1 / i.k
def location (i : Family) : ℝ := i.c * i.τ

theorem k_pos (i : Family) : 0 < i.k := mul_pos Bump.m_pos i.A_pos
theorem τ_pos (i : Family) : 0 < i.τ := one_div_pos.mpr i.k_pos

theorem τ_anti {i j : Family} (h : i.index < j.index) : j.τ < i.τ :=
  one_div_lt_one_div_of_lt i.k_pos (mul_lt_mul_of_pos_left (A_strict h) Bump.m_pos)

theorem time_order : rightFast.τ < rightSlow.τ ∧ rightSlow.τ < leftSlow.τ ∧
    leftSlow.τ < leftFast.τ :=
  ⟨τ_anti (by decide), τ_anti (by decide), τ_anti (by decide)⟩

theorem oriented {i j : Family} (h : i.index < j.index) :
    2 * (i.τ - j.τ) < j.location - i.location := by
  have h₁ := i.k_pos
  have h₂ := j.k_pos
  have hm := mul_lt_mul_of_pos_left (margin h) Bump.m_pos
  unfold location τ
  field_simp
  rw [mul_comm j.k i.k, div_lt_div_iff_of_pos_right (mul_pos h₁ h₂)]
  unfold k
  linarith only [hm]

theorem location_strict {i j : Family} (h : i.index < j.index) :
    i.location < j.location :=
  sub_pos.mp (lt_trans (mul_pos (by norm_num) (sub_pos.mpr (τ_anti h))) (oriented h))

private theorem separated_of_lt {i j : Family} (h : i.index < j.index) :
    2 * |i.τ - j.τ| < |i.c * i.τ - j.c * j.τ| := by
  change 2 * |i.τ - j.τ| < |i.location - j.location|
  rw [abs_of_pos (sub_pos.mpr (τ_anti h)), abs_sub_comm i.location,
    abs_of_pos (sub_pos.mpr (location_strict h))]
  exact oriented h

/-- The stronger separation condition of Theorem 1.1. -/
theorem separated {i j : Family} (h : i ≠ j) :
    2 * |i.τ - j.τ| < |i.c * i.τ - j.c * j.τ| := by
  rcases lt_or_gt_of_ne (index_injective.ne h) with lt | gt
  · exact separated_of_lt lt
  · rw [abs_sub_comm, abs_sub_comm (i.c * i.τ)]
    exact separated_of_lt gt

end
end MHDFourCusp.Family
