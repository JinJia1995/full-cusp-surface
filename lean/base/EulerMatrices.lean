import CartesianCusp
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The symmetric matrices of isentropic Euler

Write the state as (q,v), with sound speed κq. The coordinate none
stores q, and some j stores the j-th component of velocity. In spatial
direction j the principal matrix is the sum of transport by vⱼ and the
symmetric coupling of q with vⱼ.
-/
namespace Cusp.Euler
open Cartesian
open scoped ContDiff InnerProductSpace
noncomputable section

abbrev State (n : ℕ) := EuclideanSpace ℝ (Index n)

variable {n : ℕ}

def unit (i : Index n) : State n := EuclideanSpace.single i 1

def proj (i : Index n) : State n →L[ℝ] ℝ := EuclideanSpace.proj i

def C (κ : ℝ) (j : Fin (n+1)) (U : State n) : State n →L[ℝ] State n :=
  U (some j) • ContinuousLinearMap.id ℝ (State n) +
    (κ*U none) • ((proj (some j)).smulRight (unit none) + (proj none).smulRight (unit (some j)))

def B (n : ℕ) : LocalEnergy.Form (State n) := innerSL ℝ

@[simp] theorem unit_apply (i j : Index n) : unit i j = if j = i then 1 else 0 :=
  EuclideanSpace.single_apply i 1 j

@[simp] theorem proj_apply (i : Index n) (v : State n) : proj i v = v i := rfl

theorem C_apply (κ : ℝ) (j : Fin (n+1)) (U v : State n) :
    C κ j U v = U (some j) • v + (κ*U none) •
      (v (some j) • unit none + v none • unit (some j)) := rfl

theorem B_apply (v w : State n) : B n v w = ⟪v, w⟫_ℝ := rfl

theorem B_symm (v w : State n) : B n v w = B n w v := real_inner_comm w v

theorem B_pos (v : State n) (h : v ≠ 0) : 0 < B n v v := real_inner_self_pos.mpr h

theorem C_adj (κ : ℝ) (j : Fin (n+1)) (U v w : State n) :
    B n (C κ j U v) w = B n v (C κ j U w) := by
  simp only [B_apply,C_apply,inner_add_left,inner_add_right,real_inner_smul_left,
    real_inner_smul_right,unit,EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
    RCLike.conj_to_real,one_mul]
  ring

theorem C_smooth (κ : ℝ) (j : Fin (n+1)) : ContDiff ℝ ∞ (C κ j) := by
  have coord (i : Index n) : ContDiff ℝ ∞ (fun U : State n => U i) := (proj i).contDiff
  unfold C
  exact ((coord (some j)).smul contDiff_const).add
    ((contDiff_const.mul (coord none)).smul contDiff_const)

end
end Cusp.Euler
