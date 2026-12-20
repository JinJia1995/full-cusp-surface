import VolumeIntegral

/-!
# The lower order source for one derivative word

Young's inequality with parameter μ^(9/10) leaves the spacing on
the state and the last source square. Only the raw residual square
loses that factor, by J ≤ 1. After integration its exponent becomes
−7/10, and the last source contributes the limiting exponent −9/10.
-/

namespace Cusp.StripNorm
open MeasureTheory
noncomputable section

def jMajor (μ C d r v : ℝ) :=
  C * (3 * μ ^ (-(9:ℝ)/10) * d + μ ^ ((9:ℝ)/10) * (r + v))

theorem j_young {μ x r : ℝ} (hμ : 0 < μ) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    x * Real.sqrt r ≤ μ ^ (-(9:ℝ)/10) * x ^ 2 + μ ^ ((9:ℝ)/10) * r := by
  have ht := Real.rpow_pos_of_pos hμ ((9:ℝ)/10)
  rw [neg_div, Real.rpow_neg hμ.le]
  apply le_of_mul_le_mul_left _ ht
  rw [mul_add, ← mul_assoc _ _ (x ^ 2), mul_inv_cancel₀ ht.ne', one_mul]
  rw [show μ ^ ((9:ℝ)/10) * (μ ^ ((9:ℝ)/10) * r) =
      (μ ^ ((9:ℝ)/10) * Real.sqrt r) ^ 2 by rw [mul_pow, Real.sq_sqrt hr]; ring]
  have hs := add_nonneg (sq_nonneg (x - μ ^ ((9:ℝ)/10) * Real.sqrt r))
    (mul_nonneg ht.le (mul_nonneg hx (Real.sqrt_nonneg r)))
  linarith only [hs]

theorem j_major {μ J χ C x r v p : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hj : 0 ≤ J) (hJ : J ≤ 1) (hc : χ^2 ≤ 1) (hC : 0 ≤ C)
    (hx : 0 ≤ x) (hr : 0 ≤ r) (hv : 0 ≤ v)
    (hp : |p| ≤ C * x * (x + Real.sqrt r + Real.sqrt v)) :
    |χ^2 * (J*p)| ≤ jMajor μ C (J*x^2) r (J*v) := by
  have ht : 1 ≤ μ ^ (-(9:ℝ)/10) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
      hμ h1 (by norm_num : -(9:ℝ)/10 ≤ 0)
  have hs := add_le_add (add_le_add (le_mul_of_one_le_left (sq_nonneg x) ht)
    (j_young hμ hx hr)) (j_young hμ hx hv)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_of_le_one_left (abs_nonneg _) hc).trans ?_
  rw [abs_mul, abs_of_nonneg hj]
  refine (mul_le_mul_of_nonneg_left hp hj).trans ?_
  calc
    _ = C * (J * (x^2 + x * Real.sqrt r + x * Real.sqrt v)) := by ring
    _ ≤ C * (J * _) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hj) hC
    _ = C * (3 * μ ^ (-(9:ℝ)/10) * (J*x^2) + μ ^ ((9:ℝ)/10) * (J*r + J*v)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_of_le_one_left hr hJ) le_rfl)
        (Real.rpow_pos_of_pos hμ _).le)) hC

theorem j_major_cost {μ C W F E n d r v : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E) (hd : W * d ≤ F^2)
    (hr : W * r ≤ E * μ ^ (-(8:ℝ)/5) * F^2)
    (hv : W * v ≤ n * μ ^ (-(9:ℝ)/5) * F^2) :
    W * jMajor μ C d r v ≤ C * (3 + E + n) * μ ^ (-(9:ℝ)/10) * F^2 := by
  have hraw := TopTest.scaled_pair (a := (9:ℝ)/10) hμ hr
  have hlast := TopTest.scaled_pair (a := (9:ℝ)/10) hμ hv
  rw [show (9:ℝ)/10 + -(9:ℝ)/5 = -9/10 by norm_num] at hlast
  have he : μ ^ ((9:ℝ)/10 + -(8:ℝ)/5) ≤ μ ^ (-(9:ℝ)/10) :=
    Real.rpow_le_rpow_of_exponent_ge hμ h1 (by norm_num)
  have hraw' := hraw.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hE) (sq_nonneg _))
  have hmain := mul_le_mul_of_nonneg_left hd (show 0 ≤ 3 * μ ^ (-(9:ℝ)/10) by positivity)
  have h := mul_le_mul_of_nonneg_left (add_le_add hmain (add_le_add hraw' hlast)) hC
  unfold jMajor
  convert h using 1 <;> ring

theorem j_major_integral {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {μ C W F E n : ℝ} {d r v : Ω → ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1)
    (hC : 0 ≤ C) (hE : 0 ≤ E)
    (id₁ : Integrable d m) (ir : Integrable r m) (iv : Integrable v m)
    (hd : W * (∫ z, d z ∂m) ≤ F^2)
    (hr : W * (∫ z, r z ∂m) ≤ E * μ ^ (-(8:ℝ)/5) * F^2)
    (hv : W * (∫ z, v z ∂m) ≤ n * μ ^ (-(9:ℝ)/5) * F^2) :
    Integrable (fun z => jMajor μ C (d z) (r z) (v z)) m ∧
      W * (∫ z, jMajor μ C (d z) (r z) (v z) ∂m) ≤
        C * (3 + E + n) * μ ^ (-(9:ℝ)/10) * F^2 := by
  have hd' := id₁.const_mul (3 * μ ^ (-(9:ℝ)/10))
  have hs := (ir.add iv).const_mul (μ ^ ((9:ℝ)/10))
  simp only [Pi.add_apply] at hs
  refine ⟨(hd'.add hs).const_mul C, ?_⟩
  unfold jMajor
  rw [integral_const_mul, integral_add hd' hs, integral_const_mul, integral_const_mul,
    integral_add ir iv]
  exact j_major_cost hμ h1 hC hE hd hr hv

end
end Cusp.StripNorm
