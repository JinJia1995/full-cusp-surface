import CoreRecovery
import LocalOperator

/-!
# Two bounds without an inverse spacing

At a lower order the coefficient derivative of Z only uses k, never
k/J. At the entrance a top slope has two powers of the word weight
and therefore costs at most its ordinary squared norm.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.PressureAlgebra
open Cusp Column LocalOperator StripNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {c : Coeff (Fin 2) E} {δ : Dir (Fin 2) → Change (Fin 2) E} {P H : ℝ}

/-- Do not apply the estimate for the corrected top columns here. Such
an estimate would introduce k/J below the top order. -/
theorem variation (h : Bounds c δ P) (w : Frame.Q (Fin 2) E) (d : Dir (Fin 2)) :
    ‖c.T (column w) (δ d)‖ ≤ changeCost (Fin 2) P * ‖w‖ := by
  let u := column w
  have hs := norm_snd_le w
  have hg := (norm_fst_le w.2).trans hs
  have hu := (norm_snd_le w.2).trans hs
  have hv : ‖u.v‖ ≤ 1 * ‖w‖ := by
    rw [one_mul]
    exact (norm_fst_le w.2.2).trans hu
  have hw (i : Fin 2) : ‖u.w i‖ ≤ 1 * ‖w‖ := by
    rw [one_mul]
    exact (norm_le_pi_norm _ i).trans ((norm_snd_le w.2.2).trans hu)
  have hk (i : Fin 2) : |u.k i| ≤ 1 * ‖w‖ := by
    rw [one_mul,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans ((norm_snd_le w.2.1).trans hg)
  have hy (i : Fin 2) : ‖c.Y u i‖ ≤ (1 + P) * ‖w‖ := by
    simpa only [mul_one,Coeff.Y] using sub_bound (hw i) (scalar_bound h.slope (hk i))
  have hc (i : Fin 2) : ‖c.C i (δ d).V‖ ≤ P * P :=
    ((c.C i).le_opNorm _).trans (mul_le_mul (h.shift i) (h.dV d)
      (norm_nonneg _) ((norm_nonneg _).trans h.slope))
  have hf (i : Fin 2) : ‖(δ d).C i (c.Y u i) - u.k i • c.C i (δ d).V‖ ≤
      (P * (1 + P) + P * P) * ‖w‖ := by
    simpa only [mul_one] using sub_bound (map_bound (h.dC d i) (hy i))
      (scalar_bound (hc i) (hk i))
  simpa only [u,mul_one,Coeff.T,changeCost] using
    add_bound (map_bound (h.dM d) hv) (sum_bound hf)

theorem variation_square (h : Bounds c δ P) {A : LocalEnergy.Form E}
    (hm : ∀ v, Equivalence.Compare H (A v v) (‖v‖^2))
    (hj : 0 ≤ c.J) (hi : c.J ≤ 1) (w : Frame.Q (Fin 2) E) (p : ℝ)
    (N n : ℕ) (d : Dir (Fin 2)) :
    let v := c.T (column w) (δ d)
    c.J * A v v ≤ H * changeCost (Fin 2) P ^ 2 * density N n c.J w p := by
  intro v
  have hh := zero_le_one.trans (hm v).one
  have hb := pow_le_pow_left₀ (norm_nonneg v) (variation h w d) 2
  rw [mul_pow] at hb
  apply (mul_le_mul_of_nonneg_left
    ((hm v).forward.trans (mul_le_mul_of_nonneg_left hb hh)) hj).trans
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (full_sq w p hj hi)
    (mul_nonneg hh (sq_nonneg _)))
  ring

private theorem pair {B : ℝ} {X : Type*} [NormedAddCommGroup X] {f : Fin 2 → X} (h : ‖f‖ ≤ B) :
      Equivalence.sq f ≤ 2 * B^2 := by
    have hv (i : Fin 2) := pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm f i).trans h) 2
    rw [Equivalence.sq,Fin.sum_univ_two,two_mul]
    exact add_le_add (hv 0) (hv 1)

omit [NormedSpace ℝ E] in
theorem entrance {j d B : ℝ} (hj : 0 < j) (hi : j ≤ 1)
    (hd' : d ≤ 1) (N n : ℕ) (ht : n = N → d ≤ j)
    (w : Frame.Q (Fin 2) E) (p : ℝ) (hw : ‖w‖ ≤ B) (hp : |p| ≤ B) :
    d * density N n j w p ≤ 10 * B^2 := by
  have hs := (norm_snd_le w).trans hw
  have hg := (norm_fst_le w.2).trans hs
  have hu := (norm_snd_le w.2).trans hs
  have hk := pair (X := ℝ) (f := w.2.1.2) ((norm_snd_le w.2.1).trans hg)
  have hJ := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w.2.1).trans hg) 2
  rw [Real.norm_eq_abs,sq_abs] at hJ
  have hx := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w).trans hw) 2
  have hφ := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at hφ
  have hv := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w.2.2).trans hu) 2
  have hy := pair (X := E) (f := w.2.2.2) ((norm_snd_le w.2.2).trans hu)
  have hb : base w p ≤ 5 * B^2 := by
    unfold base
    linarith only [hk,hJ,hx,hφ]
  have hc : j * state w ≤ 3 * B^2 := by
    apply (mul_le_of_le_one_left (state_nonneg w) hi).trans
    unfold state
    linarith only [hv,hy]
  have h₁ := mul_le_of_le_one_left (add_nonneg (base_nonneg w p)
    (mul_nonneg hj.le (state_nonneg w))) hd'
  have h₂ : d * (if n = N then Equivalence.sq w.2.1.2 / j else 0) ≤ 2*B^2 := by
    split
    next he =>
      rw [← mul_div_assoc]
      exact ((div_le_iff₀ hj).mpr
        (by rw [mul_comm (Equivalence.sq w.2.1.2) j]
            exact mul_le_mul_of_nonneg_right (ht he) (Equivalence.sq_nonnegative _))).trans hk
    next => rw [mul_zero]; positivity
  rw [density,mul_add]
  linarith only [hb,hc,h₁,h₂]

end MHDFourCusp.PressureAlgebra
end
