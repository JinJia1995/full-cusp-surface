import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The mixed integrals in Section 9

The cutoff and the constant derivative weights can be included in Z and Y.
We integrate a square with two independent scales U and V. This also proves
integrability of the product from that of the two weighted squares.
-/

namespace Cusp.Mixed

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {m : Measure X}
variable {J Z Y : X → ℝ} {μ F : ℝ}

theorem square_bound {c j U V : ℝ} (hc : 0 < c) (hj : c ≤ j)
    (hU : 0 < U) (hV : 0 < V) (z y : ℝ) :
    |z * y| ≤ (V^2 * (j * z^2) + U^2 * (j * y^2)) / (2 * c * U * V) := by
  apply (le_div_iff₀ (by positivity : 0 < 2 * c * U * V)).mpr
  have h := sq_nonneg (V * |z| - U * |y|)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at h
  rw [abs_mul]
  linarith only [mul_le_mul_of_nonneg_left hj (by positivity : 0 ≤ 2 * U * V * |z| * |y|),
    mul_nonneg (hc.le.trans hj) h]

/-- A weighted Cauchy–Schwarz bound on an arbitrary measure space.
There is no division by the energy F, which may vanish. -/
theorem weighted_pairing {c U V : ℝ} (hc : 0 < c) (hU : 0 < U) (hV : 0 < V)
    (hJ : ∀ᵐ x ∂m, c ≤ J x) (mz : AEMeasurable Z m) (my : AEMeasurable Y m)
    (iz : Integrable (fun x => J x * Z x ^ 2) m)
    (iy : Integrable (fun x => J x * Y x ^ 2) m)
    (hz : (∫ x, J x * Z x ^ 2 ∂m) ≤ U^2 * F^2)
    (hy : (∫ x, J x * Y x ^ 2 ∂m) ≤ V^2 * F^2) :
    Integrable (fun x => Z x * Y x) m ∧
      (∫ x, |Z x * Y x| ∂m) ≤ U * V / c * F^2 := by
  have hd : 0 < 2 * c * U * V := by positivity
  have hpoint : ∀ᵐ x ∂m, |Z x * Y x| ≤
      (V^2 * (J x * Z x ^ 2) + U^2 * (J x * Y x ^ 2)) / (2 * c * U * V) :=
    hJ.mono fun x hx => square_bound hc hx hU hV _ _
  have i₁ := iz.const_mul (V^2)
  have i₂ := iy.const_mul (U^2)
  have ig := (i₁.add i₂).div_const (2 * c * U * V)
  have ip : Integrable (fun x => Z x * Y x) m := by
    apply ig.mono' (mz.mul my).aestronglyMeasurable
    simpa only [Real.norm_eq_abs] using hpoint
  refine ⟨ip, ?_⟩
  calc
    _ ≤ ∫ x, (V^2 * (J x * Z x ^ 2) + U^2 * (J x * Y x ^ 2)) / (2 * c * U * V) ∂m :=
      integral_mono_ae ip.abs ig hpoint
    _ ≤ (V^2 * (U^2 * F^2) + U^2 * (V^2 * F^2)) / (2 * c * U * V) := by
      rw [integral_div, integral_add i₁ i₂, integral_const_mul, integral_const_mul]
      exact div_le_div_of_nonneg_right (add_le_add
        (mul_le_mul_of_nonneg_left hz (sq_nonneg V))
        (mul_le_mul_of_nonneg_left hy (sq_nonneg U))) hd.le
    _ = _ := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hd.ne' hc.ne']
      ring

/-- The gain in Y pays for three tenths of the factor μ⁻¹. -/
theorem sharp_mixed (hμ : 0 < μ) (hJ : ∀ᵐ x ∂m, μ ≤ J x)
    (mz : AEMeasurable Z m) (my : AEMeasurable Y m)
    (iz : Integrable (fun x => J x * Z x ^ 2) m)
    (iy : Integrable (fun x => J x * Y x ^ 2) m)
    (hz : (∫ x, J x * Z x ^ 2 ∂m) ≤ F^2)
    (hy : (∫ x, J x * Y x ^ 2 ∂m) ≤ μ ^ (3/5 : ℝ) * F^2) :
    Integrable (fun x => Z x * Y x) m ∧
      (∫ x, |Z x * Y x| ∂m) ≤ μ ^ (-7/10 : ℝ) * F^2 := by
  have h := weighted_pairing (F := F) hμ zero_lt_one
    (Real.rpow_pos_of_pos hμ (3/10 : ℝ)) hJ mz my iz iy (by simpa using hz)
    (by rw [sq, ← Real.rpow_add hμ, show (3/10 : ℝ) + 3/10 = 3/5 by norm_num]; exact hy)
  rw [one_mul, ← Real.rpow_sub_one hμ.ne', show (3/10 : ℝ) - 1 = -7/10 by norm_num] at h
  exact h

/-- The common exponent used when adding the error terms in (top). -/
theorem exponent_comparison (hμ : 0 < μ) (hμ₁ : μ ≤ 1) :
    μ ^ (-7/10 : ℝ) ≤ μ ^ (-4/5 : ℝ) :=
  Real.rpow_le_rpow_of_exponent_ge hμ hμ₁ (by norm_num)

/-- With p time derivatives, the gain in Y is needed only if p is positive.
For p = 0 even measurability of Y is unnecessary. -/
theorem counted_mixed (p : ℕ) (hμ : 0 < μ) (hμ₁ : μ ≤ 1) (hJ : ∀ᵐ x ∂m, μ ≤ J x)
    (mz : AEMeasurable Z m) (iz : Integrable (fun x => J x * Z x ^ 2) m)
    (hz : (∫ x, J x * Z x ^ 2 ∂m) ≤ F^2)
    (gain : 0 < p → AEMeasurable Y m ∧ Integrable (fun x => J x * Y x ^ 2) m ∧
      (∫ x, J x * Y x ^ 2 ∂m) ≤ μ ^ (3/5 : ℝ) * F^2) :
    Integrable (fun x => (p : ℝ) * |Z x * Y x|) m ∧
      (∫ x, (p : ℝ) * |Z x * Y x| ∂m) ≤ (p : ℝ) * μ ^ (-4/5 : ℝ) * F^2 := by
  rcases Nat.eq_zero_or_pos p with hp | hp
  · subst p
    simp
  obtain ⟨my, iy, hy⟩ := gain hp
  obtain ⟨ip, h⟩ := sharp_mixed hμ hJ mz my iz iy hz hy
  refine ⟨ip.abs.const_mul _, ?_⟩
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.trans
    (mul_le_mul_of_nonneg_right (exponent_comparison hμ hμ₁) (sq_nonneg F))) (by positivity)

/-- For the unweighted remainder the two losses are μ⁻¹ᐟ² and μ⁻³ᐟ¹⁰.
Here they are supplied as bounds on the two square integrals. -/
theorem remainder_pairing {Err : X → ℝ} (hμ : 0 < μ)
    (mz : AEMeasurable Z m) (me : AEMeasurable Err m)
    (iz : Integrable (fun x => Z x ^ 2) m) (ie : Integrable (fun x => Err x ^ 2) m)
    (hz : (∫ x, Z x ^ 2 ∂m) ≤ μ⁻¹ * F^2)
    (he : (∫ x, Err x ^ 2 ∂m) ≤ μ ^ (-3/5 : ℝ) * F^2) :
    Integrable (fun x => Z x * Err x) m ∧
      (∫ x, |Z x * Err x| ∂m) ≤ μ ^ (-4/5 : ℝ) * F^2 := by
  have hU : (μ ^ (-1/2 : ℝ))^2 = μ⁻¹ := by
    rw [sq, ← Real.rpow_add hμ, show (-1/2 : ℝ) + -1/2 = -1 by norm_num,
      Real.rpow_neg hμ.le, Real.rpow_one]
  have hV : (μ ^ (-3/10 : ℝ))^2 = μ ^ (-3/5 : ℝ) := by
    rw [sq, ← Real.rpow_add hμ, show (-3/10 : ℝ) + -3/10 = -3/5 by norm_num]
  have h := weighted_pairing (J := fun _ => 1) (F := F) zero_lt_one
    (Real.rpow_pos_of_pos hμ (-1/2 : ℝ)) (Real.rpow_pos_of_pos hμ (-3/10 : ℝ))
    (Filter.Eventually.of_forall fun _ => le_rfl) mz me
    (by simpa only [one_mul] using iz) (by simpa only [one_mul] using ie)
    (by simpa only [one_mul, hU] using hz) (by simpa only [one_mul, hV] using he)
  rw [div_one, ← Real.rpow_add hμ, show (-1/2 : ℝ) + -3/10 = -4/5 by norm_num] at h
  exact h

end Cusp.Mixed
