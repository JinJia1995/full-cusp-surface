import MHDFourCusp.LowerMatrixRemainder

/-!
# Absorption of the two normal matrix errors

There are two alternatives. Where the derivative d of m is large,
the square already present in the normal flux absorbs the cross
term. Elsewhere the spacing j is bounded below by j₀, so the original
energy density suffices. We use only one quarter of the damping.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.LowerMatrix
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (Fields partialD Graph line along_line CoefficientBounds)
open PressureEnergy.Solution (graph)
open LocalEnergy (Form sliceDeriv)
open scoped ContDiff

variable {q : Chart} {x : Point} {cut : ℝ → ℝ} {ν L : ℝ}


structure Threshold (G L H c j₀ T m d j : ℝ) : Prop where
  floor : 0 < j₀
  nonneg : 0 ≤ T
  derivative : |d| ≤ T
  small : 24 * H * L^3 * |m| ≤ c
  alternative : 16 * (H * G * L)^2 ≤ c*d ∨ j₀ ≤ j

def rate (L j₀ T : ℝ) := L/j₀ + 8*L^3*(2+T) + 2*L^2

variable {G H c j₀ T m d j μ a b X Y : ℝ}

theorem rate_nonneg (hl : 0 ≤ L) (h₀ : 0 < j₀) (ht : 0 ≤ T) :
    0 ≤ rate L j₀ T := by unfold rate; positivity

theorem young (hc : 0 < c) (hH : 0 < H) (hd : 0 ≤ d)
    (hh : 16 * (H * G * L)^2 ≤ c*d)
    (hx : a^2 ≤ H * X) (hy : b^2 ≤ H * Y) :
    G * L * a * b ≤ (d*X + c*Y)/8 := by
  have he : 8*H*(G*L*a*b) ≤ d*a^2 + c*b^2 := by
    apply le_of_mul_le_mul_left _ hc
    linarith only [sq_nonneg (4*H*G*L*a-c*b),mul_le_mul_of_nonneg_right hh (sq_nonneg a)]
  apply le_of_mul_le_mul_left _ hH
  linarith only [he,mul_le_mul_of_nonneg_left hx hd,mul_le_mul_of_nonneg_left hy hc.le]

theorem sqrt_bound (hp : 0 < μ) (hi : μ ≤ j) :
    Real.sqrt j ≤ μ ^ (-(1:ℝ)/2) * j := by
  have hs := Real.sqrt_le_sqrt hi
  have hj := hp.le.trans hi
  rw [neg_div,Real.rpow_neg hp.le,← Real.sqrt_eq_rpow,inv_mul_eq_div,
    le_div_iff₀ (Real.sqrt_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hj)

theorem remainder_le (h : Threshold G L H c j₀ T m d j) (hp : 0 < μ) (hi : μ ≤ j)
    (hu : j ≤ 1) (hl : 0 ≤ L) (hc : 0 < c) (hH : 0 < H)
    (hy : b^2 ≤ H * Y) :
    L/j₀ * j * b^2 + remainderCost L m d j * b^2 ≤
      c*Y/8 + rate L j₀ T * μ ^ (-(1:ℝ)/2) * (j*b^2) := by
  have hj := hp.le.trans hi
  have h₀ := h.floor
  have ht := h.nonneg
  have hm : 3*L^3*|m| * b^2 ≤ c*Y/8 := by
    apply le_of_mul_le_mul_left _ hH
    linarith only [mul_le_mul_of_nonneg_right h.small (sq_nonneg b),
      mul_le_mul_of_nonneg_left hy hc.le]
  have h₁ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (add_le_add_right h.derivative (2:ℝ)) hj)
    (show 0 ≤ 8*L^3 by positivity)
  have h₂ := sqrt_bound hp hi
  have h₃ : j ≤ μ ^ (-(1:ℝ)/2) * j :=
    ((Real.mul_self_sqrt hj).symm.le.trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hu))).trans h₂
  have h₄ : L/j₀*j + 8*L^3*(2+|d|)*j + 2*L^2*Real.sqrt j ≤
      rate L j₀ T * μ ^ (-(1:ℝ)/2) * j := by
    unfold rate
    linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*L^2 by positivity),
      mul_le_mul_of_nonneg_left h₃ (show 0 ≤ L/j₀ + 8*L^3*(2+T) by positivity)]
  unfold remainderCost
  linarith only [hm,mul_le_mul_of_nonneg_right h₄ (sq_nonneg b)]

theorem absorb (h : Threshold G L H c j₀ T m d j)
    (hp : 0 < μ) (hi : μ ≤ j) (hu : j ≤ 1) (hl : 0 ≤ L) (hc : 0 < c) (hH : 0 < H)
    (hd : 0 ≤ d) (hx : a^2 ≤ H * X) (hy : b^2 ≤ H * Y)
    {w s : ℝ} (hw : |w| ≤ G * L * a * b) (hw' : |w| ≤ L * b^2)
    (hs : |s| ≤ remainderCost L m d j * b^2) :
    |w + s| ≤ 1/4 * (d*X+c*Y) + rate L j₀ T * μ ^ (-(1:ℝ)/2) * (j*b^2) := by
  have hx' := mul_nonneg hd (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hx) hH)
  have hy' := mul_nonneg hc.le (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hy) hH)
  have h₀ := h.floor
  have hj := hp.le.trans hi
  have hw₀ : |w| ≤ (d*X+c*Y)/8 + L/j₀ * j * b^2 := by
    rcases h.alternative with h₁|h₁
    · exact (hw.trans (young hc hH hd h₁ hx hy)).trans (le_add_of_nonneg_right (by positivity))
    · have h₂ : L ≤ L/j₀ * j := by
        exact (div_mul_cancel₀ L h₀.ne').symm.le.trans
          (mul_le_mul_of_nonneg_left h₁ (div_nonneg hl h₀.le))
      exact (hw'.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))).trans
        (le_add_of_nonneg_left (div_nonneg (add_nonneg hx' hy') (by norm_num)))
  linarith only [abs_add_le w s,hw₀,hs,remainder_le h hp hi hu hl hc hH hy,hx']

end MHDFourCusp.MHD.PressureWord.LowerMatrix
end
