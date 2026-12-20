import Spatial

/-!
# Normalizing a continuous test on a slice

The test has a floor μ and a ceiling μ^(3/5). We choose its scale
from the mass of U under the desired cutoff. The floor and the
rescaled cutoff each cost at most F² in the tested integral.
-/

namespace Cusp.StripNorm
open MeasureTheory

variable {μ F C : ℝ}

theorem weight_scale {u : ℝ} (hm : 0 < μ) (h1 : μ ≤ 1)
    (hu : 0 ≤ u) (hF : μ * u ≤ F^2) :
    ∃ c : ℝ, 0 < c ∧ c ≤ μ ^ ((3:ℝ)/5) ∧ c * u ≤ F^2 ∧
      F^2 ≤ c * (u + μ ^ (-(3:ℝ)/5) * F^2) := by
  by_cases hz : F = 0
  · have hle : μ ≤ μ ^ ((3:ℝ)/5) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm h1
        (by norm_num : (3:ℝ)/5 ≤ 1)
    refine ⟨μ,hm,hle,hF,?_⟩
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    exact mul_nonneg hm.le hu
  let b := u + μ ^ (-(3:ℝ)/5) * F^2
  have hb : 0 < b := add_pos_of_nonneg_of_pos hu
    (mul_pos (Real.rpow_pos_of_pos hm _) (sq_pos_of_ne_zero hz))
  have he : F^2 / b * b = F^2 := div_mul_cancel₀ _ hb.ne'
  refine ⟨F^2 / b, div_pos (sq_pos_of_ne_zero hz) hb, (div_le_iff₀ hb).mpr ?_, ?_, he.ge⟩
  · unfold b
    rw [mul_add, ← mul_assoc _ _ (F^2), ← Real.rpow_add hm,
      show (3:ℝ)/5 + -(3:ℝ)/5 = 0 by norm_num, Real.rpow_zero, one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (Real.rpow_pos_of_pos hm _).le hu)
  · exact (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (Real.rpow_pos_of_pos hm _).le (sq_nonneg F)))
      (div_nonneg (sq_nonneg F) hb.le)).trans_eq he

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m] {U Q : Ω → ℝ}

theorem weight_continuous (hm : 0 < μ) (h1 : μ ≤ 1) (hC : 0 ≤ C)
    (hu : Continuous U) (hq : Continuous Q) (hu0 : ∀ z, 0 ≤ U z) (hq0 : ∀ z, 0 ≤ Q z)
    (hF : μ * (∫ z, U z ∂m) ≤ F^2)
    (test : ∀ η : Ω → ℝ, Continuous η → (∀ z, μ ≤ η z) →
      (∀ z, η z ≤ μ ^ ((3:ℝ)/5)) → (∫ z, η z * U z ∂m) ≤ 2 * F^2 →
      (∫ z, η z * Q z ∂m) ≤ C * F^2)
    (θ : Ω → ℝ) (hθ : Continuous θ) (hθ0 : ∀ z, 0 ≤ θ z) (hθ1 : ∀ z, θ z ≤ 1) :
    (∫ z, θ z * Q z ∂m) ≤ C * ((∫ z, θ z * U z ∂m) + μ ^ (-(3:ℝ)/5) * F^2) := by
  have iu := Spatial.integrable_slice m hu
  have it := Spatial.integrable_slice m (hθ.mul hu)
  have hu' : 0 ≤ ∫ z, θ z * U z ∂m := integral_nonneg fun z => mul_nonneg (hθ0 z) (hu0 z)
  have hu'' := integral_mono it iu (fun z => mul_le_of_le_one_left (hu0 z) (hθ1 z))
  obtain ⟨c,hc,hle,hcost,hgain⟩ := weight_scale hm h1 hu'
    ((mul_le_mul_of_nonneg_left hu'' hm.le).trans hF)
  let η := fun z => max μ (c * θ z)
  have hη : Continuous η := continuous_const.max (continuous_const.mul hθ)
  have hbase : μ ≤ μ ^ ((3:ℝ)/5) := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hm h1
      (by norm_num : (3:ℝ)/5 ≤ 1)
  have hup (z : Ω) : η z ≤ μ ^ ((3:ℝ)/5) :=
    max_le hbase ((mul_le_of_le_one_right hc.le (hθ1 z)).trans hle)
  have hbudget : (∫ z, η z * U z ∂m) ≤ 2 * F^2 := by
    have hb := integral_mono (Spatial.integrable_slice m (hη.mul hu))
      ((iu.const_mul μ).add (it.const_mul c)) (fun z => by
        change η z * U z ≤ μ * U z + c * (θ z * U z)
        rw [← mul_assoc, ← add_mul]
        exact mul_le_mul_of_nonneg_right (max_le
          (le_add_of_nonneg_right (mul_nonneg hc.le (hθ0 z)))
          (le_add_of_nonneg_left hm.le)) (hu0 z))
    rw [integral_add' (iu.const_mul μ) (it.const_mul c), integral_const_mul,
      integral_const_mul] at hb
    exact hb.trans ((add_le_add hF hcost).trans_eq (two_mul _).symm)
  have hupper := test η hη (fun _ => le_max_left _ _) hup hbudget
  apply le_of_mul_le_mul_left _ hc
  rw [← integral_const_mul, mul_left_comm c C]
  refine (integral_mono ((Spatial.integrable_slice m (hθ.mul hq)).const_mul c)
    (Spatial.integrable_slice m (hη.mul hq)) ?_).trans
      (hupper.trans (mul_le_mul_of_nonneg_left hgain hC))
  intro z
  change c * (θ z * Q z) ≤ η z * Q z
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (hq0 z)

end Cusp.StripNorm
