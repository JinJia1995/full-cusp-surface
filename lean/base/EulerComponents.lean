import EulerSymbols

/-!
# The acoustic matrix in coordinates

Subtracting the selected speed cancels the transport part of the matrix.
The remaining terms involve the velocity along the normal and the coupling
of the scalar component to the normal.
-/

namespace Cusp.Euler

open Cartesian

variable {n : ℕ}

theorem state_sum_apply (f : Fin n → State n) (i : Index n) :
    (∑ j, f j) i = ∑ j, f j i :=
  map_sum (proj i) f Finset.univ

theorem matrix_component (κ s : ℝ) (p : State n × (Fin n → ℝ)) (v : State n) (i : Index n) :
    matrix κ s p v i = κ * p.1 none *
      ((v (some 0) - ∑ j, p.2 j * v (some j.succ)) * unit none i +
        v none * normal p.2 i - s * len p.2 * v i) := by
  have sum :
      (∑ j, p.2 j * (p.1 (some j.succ) * v i + κ * p.1 none *
        (v (some j.succ) * unit none i + v none * unit (some j.succ) i))) =
      (∑ j, p.2 j * p.1 (some j.succ)) * v i + κ * p.1 none *
        ((∑ j, p.2 j * v (some j.succ)) * unit none i +
          v none * (∑ j, p.2 j * unit (some j.succ) i)) := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [matrix, speed, normal, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, C_apply, PiLp.sub_apply, PiLp.add_apply,
    state_sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [sum]
  ring

theorem matrix_none (κ s : ℝ) (p : State n × (Fin n → ℝ)) (v : State n) :
    matrix κ s p v none = κ * p.1 none *
      (v (some 0) - (∑ i, p.2 i * v (some i.succ)) - s * len p.2 * v none) := by
  rw [matrix_component]
  simp [normal, PiLp.sub_apply, state_sum_apply, PiLp.smul_apply]

theorem matrix_zero (κ s : ℝ) (p : State n × (Fin n → ℝ)) (v : State n) :
    matrix κ s p v (some 0) = κ * p.1 none *
      (v none - s * len p.2 * v (some 0)) := by
  rw [matrix_component]
  simp [normal, PiLp.sub_apply, state_sum_apply, PiLp.smul_apply,
    fun i : Fin n => (Fin.succ_ne_zero i).symm]

theorem matrix_succ (κ s : ℝ) (p : State n × (Fin n → ℝ)) (v : State n) (i : Fin n) :
    matrix κ s p v (some i.succ) = κ * p.1 none *
      (-p.2 i * v none - s * len p.2 * v (some i.succ)) := by
  rw [matrix_component]
  simp [normal, PiLp.sub_apply, state_sum_apply, PiLp.smul_apply, mul_comm (v none)]

end Cusp.Euler
