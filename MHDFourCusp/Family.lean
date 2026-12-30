import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The four magnetosonic families

We index the families in increasing order of speed in the rest frame.
The paper numbers include the two Alfvén waves and the transport wave.
-/

namespace MHDFourCusp

inductive Family where
  | leftFast | leftSlow | rightSlow | rightFast
  deriving DecidableEq, Fintype, Repr

namespace Family
noncomputable section

def index : Family → ℕ
  | leftFast => 1
  | leftSlow => 3
  | rightSlow => 5
  | rightFast => 7

theorem index_injective : Function.Injective index := by
  intro i j
  cases i <;> cases j <;> simp [index]

def sign : Family → ℝ
  | leftFast | leftSlow => -1
  | rightSlow | rightFast => 1

/-- The sign selecting a root of the quadratic in the squared speed. -/
def branch : Family → ℝ
  | leftFast | rightFast => 1
  | leftSlow | rightSlow => -1

theorem sign_cases (i : Family) : i.sign = 1 ∨ i.sign = -1 := by
  cases i <;> simp [sign]

theorem branch_cases (i : Family) : i.branch = 1 ∨ i.branch = -1 := by
  cases i <;> simp [branch]

@[simp] theorem sign_sq (i : Family) : i.sign ^ 2 = 1 := by
  rcases i.sign_cases with h|h <;> norm_num [h]

@[simp] theorem branch_sq (i : Family) : i.branch ^ 2 = 1 := by
  rcases i.branch_cases with h|h <;> norm_num [h]

def d : ℝ := Real.sqrt 5
theorem d_sq : d ^ 2 = 5 := Real.sq_sqrt (by norm_num)
theorem d_lower : 2 < d := by
  have h : 0 ≤ d := Real.sqrt_nonneg _
  nlinarith [d_sq]
theorem d_upper : d < 3 := by nlinarith [d_sq]

def speed (i : Family) : ℝ := (d + i.branch) / 2
def c (i : Family) : ℝ := i.sign * i.speed

theorem speed_pos (i : Family) : 0 < i.speed := by
  unfold speed
  rcases i.branch_cases with h|h <;> linarith [d_lower]

theorem c_ne (i : Family) : i.c ≠ 0 := by
  apply mul_ne_zero _ i.speed_pos.ne'
  rcases i.sign_cases with h|h <;> norm_num [h]

theorem abs_c (i : Family) : |i.c| = i.speed := by
  rw [c, abs_mul, abs_of_pos i.speed_pos]
  rcases i.sign_cases with h|h <;> norm_num [h]

theorem speed_sq (i : Family) : i.speed ^ 2 = (3 + i.branch * d) / 2 := by
  unfold speed
  linarith [d_sq, i.branch_sq]

theorem c_sq (i : Family) : i.c ^ 2 = (3 + i.branch * d) / 2 := by
  rw [c, mul_pow, sign_sq, one_mul, speed_sq]

theorem dispersion (i : Family) : (i.c ^ 2 - 1)^2 - i.c ^ 2 = 0 := by
  rw [i.c_sq]
  have h : (i.branch * d)^2 = 5 := by rw [mul_pow, branch_sq, d_sq, one_mul]
  linarith

theorem c_strict {i j : Family} (h : i.index < j.index) : i.c < j.c := by
  cases i <;> cases j <;> norm_num [index, c, sign, speed, branch] at h ⊢ <;>
    linarith [d_lower]

theorem c_injective : Function.Injective c := by
  intro i j h
  rcases lt_trichotomy i.index j.index with lt|eq|gt
  · exact ((c_strict lt).ne h).elim
  · exact index_injective eq
  · exact ((c_strict gt).ne h.symm).elim

end
end Family
end MHDFourCusp
