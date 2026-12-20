import CellBall
import CartesianAxes

/-!
# Scaling a smooth perturbation of a plane field

Multiplying the perturbation by a constant multiplies each spatial
derivative of the difference by the same constant. The mass
thus scales quadratically. A single bound for the amplitude then
works for all prescribed sizes, including zero.
-/
namespace Cusp.Cartesian
open Strip SimpleWave
open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mass_scale (N : ℕ) (a b : Point n) (g h : Space n → E)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (r : ℝ) :
    Reg.mass e none N a b (Axes.origin e none) (spatial n) (g + r • h) g 0 =
      r^2 * Reg.mass e none N a b (Axes.origin e none) (spatial n) (g + h) g 0 := by
  have full : ContDiff ℝ ∞ (g + h) := hg.add hh
  have scaled : ContDiff ℝ ∞ (g + r • h) := hg.add (hh.const_smul r)
  have scale := Reg.smoothJet_scale e a b (Axes.origin e none) (spatial n) 0 full scaled hg
    (c := r) (fun x => by rw [Pi.add_apply,Pi.add_apply,add_sub_cancel_left]; rfl)
  rw [Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ scaled hg,
    Reg.mass_eq_jet_sum _ _ _ _ _ _ _ _ _ _ full hg,Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [scale α,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]

theorem mass_small (N : ℕ) (a b : Point n) (g h : Space n → E)
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ ξ r : ℝ, 0 ≤ ξ → |r| ≤ c*ξ →
      Reg.mass e none N a b (Axes.origin e none) (spatial n) (g + r • h) g 0 ≤ (ξ*δ)^2 := by
  let M := Reg.mass e none N a b (Axes.origin e none) (spatial n) (g + h) g 0
  let q := max 1 (Real.sqrt M)
  have pos : 0 < q := zero_lt_one.trans_le (le_max_left _ _)
  have bound : M ≤ q^2 := (Real.sqrt_le_iff.mp
    (show Real.sqrt M ≤ q from le_max_right _ _)).2
  refine ⟨δ/q,div_pos hδ pos,?_⟩
  intro ξ r _ hr
  have size : |r| * q ≤ ξ*δ := by
    refine (mul_le_mul_of_nonneg_right hr pos.le).trans_eq ?_
    rw [mul_right_comm,div_mul_cancel₀ _ pos.ne',mul_comm]
  rw [mass_scale N a b g h hg hh r]
  calc
    r^2*M ≤ r^2*q^2 := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = (|r| * q)^2 := by rw [mul_pow,sq_abs]
    _ ≤ (ξ*δ)^2 := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) pos.le) size 2

end Cusp.Cartesian
