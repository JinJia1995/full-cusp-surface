import JetPair
import Equivalence

/-!
# The mixed term with the number of time derivatives

Young's inequality in the symmetrizing form separates the Z square
from the uncorrected transverse square. The parameter μ^(3/10)
leaves μ^(-7/10) in front of the first weighted square and μ^(-13/10)
in front of the second. The estimate here is entirely pointwise.
-/

namespace Cusp.TopTest.Jet
open Coupling Equivalence

theorem spaced_power {μ J z : ℝ} (hm : 0 < μ) (hl : μ ≤ J) (hz : 0 ≤ z) (p : ℝ) :
    μ ^ p * z ≤ μ ^ (p - 1) * (J * z) := by
  calc
    _ = μ ^ (p - 1) * (μ * z) := by
      rw [← mul_assoc, ← Real.rpow_add_one hm.ne', sub_add_cancel]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl hz)
      (Real.rpow_nonneg hm.le _)

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  (j : Jet ι E) {a M H μ D : ℝ}

theorem time_pair_abs (hg : Bounds j.c a M) (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2))
    (hm : 0 < μ) (hl : μ ≤ j.c.J) (hD : |j.dJ .t| ≤ D) :
    |mixed j.A j.c j.u j.p (j.dJ .t)| ≤ (j.p : ℝ) * D *
      (μ ^ (-7/10 : ℝ) * (j.c.J * j.columnSquare) +
        H * M * μ ^ (-13/10 : ℝ) * (j.c.J * sq (j.c.Y j.u))) := by
  let Z := j.c.Z j.u
  let Y := transverse j.c j.u
  have hH : 0 ≤ H := zero_le_one.trans (hs Z).one
  have hM : 0 ≤ M := zero_le_one.trans hg.one
  have hp : 0 ≤ (j.p : ℝ) := Nat.cast_nonneg _
  have hc := Real.rpow_pos_of_pos hm (3/10 : ℝ)
  have hz : j.A Z Z ≤ j.columnSquare :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => j.pos _)
  have hx : μ ^ (3/10 : ℝ) * j.A Z Z ≤ μ ^ (-7/10 : ℝ) * (j.c.J * j.columnSquare) := by
    refine (mul_le_mul_of_nonneg_left hz hc.le).trans ?_
    have h := spaced_power hm hl ((j.pos Z).trans hz) (3/10)
    rwa [show (3/10 : ℝ) - 1 = -7/10 by norm_num] at h
  have hy : j.A Y Y / μ ^ (3/10 : ℝ) ≤
      H * M * μ ^ (-13/10 : ℝ) * (j.c.J * sq (j.c.Y j.u)) := by
    have h := spaced_power hm hl (sq_nonnegative (j.c.Y j.u)) (-(3/10))
    rw [show -(3/10 : ℝ) - 1 = -13/10 by norm_num] at h
    calc
      _ ≤ H * (M * sq (j.c.Y j.u)) / μ ^ (3/10 : ℝ) :=
        div_le_div_of_nonneg_right ((hs Y).forward.trans
          (mul_le_mul_of_nonneg_left (hg.transverse_sq j.u) hH)) hc.le
      _ = H * M * (μ ^ (-(3/10 : ℝ)) * sq (j.c.Y j.u)) := by
        rw [Real.rpow_neg hm.le, div_eq_mul_inv]
        ring
      _ ≤ _ := by
        rw [mul_assoc (H * M) (μ ^ (-13/10 : ℝ))]
        exact mul_le_mul_of_nonneg_left h (mul_nonneg hH hM)
  have hpair := (form_young j.A j.frame.symm j.pos Z Y hc).trans (add_le_add hx hy)
  calc
    _ = (j.p : ℝ) * |j.dJ .t| * |2 * j.A Z Y| := by
      unfold mixed
      rw [show 2 * (j.p : ℝ) * j.dJ .t * j.A Z Y =
        ((j.p : ℝ) * j.dJ .t) * (2 * j.A Z Y) by ring, abs_mul,
        abs_mul (j.p : ℝ), abs_of_nonneg hp]
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hD hp) hpair (abs_nonneg _)
      (mul_nonneg hp ((abs_nonneg _).trans hD))

theorem time_pair (hg : Bounds j.c a M) (hs : ∀ v, Compare H (j.A v v) (‖v‖ ^ 2))
    (hm : 0 < μ) (hl : μ ≤ j.c.J) (hD : |j.dJ .t| ≤ D) :
    mixed j.A j.c j.u j.p (j.dJ .t) ≤ (j.p : ℝ) * D *
      (μ ^ (-7/10 : ℝ) * (j.c.J * j.columnSquare) +
        H * M * μ ^ (-13/10 : ℝ) * (j.c.J * sq (j.c.Y j.u))) :=
  (le_abs_self _).trans (j.time_pair_abs hg hs hm hl hD)

end Cusp.TopTest.Jet
