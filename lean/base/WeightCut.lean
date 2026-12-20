import WeightTest

/-!
# Localization on an arbitrary measurable set

For D = Q − C U, every restricted integral of D is bounded by the
integral of its positive part. Continuous functions of D approximate
this positive part with a uniform additive error. This step needs
no regularity of the boundary of the set or of the measure.
-/

namespace Cusp.StripNorm
open MeasureTheory Set

theorem positive_part_test (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    max x 0 ≤ max x 0 / (max x 0 + ε) * x + ε := by
  rcases le_total x 0 with hx | hx
  · rw [max_eq_right hx, zero_div, zero_mul, zero_add]
    exact he.le
  rw [max_eq_left hx, div_mul_eq_mul_div, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg ε]

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]

theorem indicator_from_continuous {D : Ω → ℝ} {B : ℝ} (hd : Continuous D)
    (test : ∀ θ : Ω → ℝ, Continuous θ → (∀ z, 0 ≤ θ z) → (∀ z, θ z ≤ 1) →
      (∫ z, θ z * D z ∂m) ≤ B) {s : Set Ω} (hs : MeasurableSet s) :
    (∫ z, s.indicator D z ∂m) ≤ B := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε := δ / (m.real univ + 1)
  have he : 0 < ε := div_pos hδ (by positivity)
  have he' : m.real univ * ε ≤ δ := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_eq
      (div_mul_cancel₀ δ (by positivity : m.real univ + 1 ≠ 0))
  let θ := fun z => max (D z) 0 / (max (D z) 0 + ε)
  have hm := hd.max (continuous_const (y := (0 : ℝ)))
  have hp (z : Ω) : 0 < max (D z) 0 + ε := add_pos_of_nonneg_of_pos (le_max_right _ _) he
  have hθ : Continuous θ := hm.div (hm.add continuous_const) (fun z => (hp z).ne')
  have ht := test θ hθ (fun z => div_nonneg (le_max_right _ _) (hp z).le)
    (fun z => (div_le_one (hp z)).mpr (le_add_of_nonneg_right he.le))
  have it := Spatial.integrable_slice m (hθ.mul hd)
  have ie : Integrable (fun _ : Ω => ε) m := integrable_const _
  have hi := integral_mono ((Spatial.integrable_slice m hd).indicator hs) (it.add ie)
    (fun z => by
      have hmax : s.indicator D z ≤ max (D z) 0 := by
        by_cases hz : z ∈ s
        · rw [indicator_of_mem hz]
          exact le_max_left _ _
        rw [indicator_of_not_mem hz]
        exact le_max_right _ _
      exact hmax.trans (positive_part_test (D z) he))
  rw [integral_add' it ie, integral_const, smul_eq_mul] at hi
  exact hi.trans (add_le_add ht he')

theorem weight_local {μ F C : ℝ} {U Q : Ω → ℝ}
    (hm : 0 < μ) (h1 : μ ≤ 1) (hC : 0 ≤ C) (hu : Continuous U) (hq : Continuous Q)
    (hu0 : ∀ z, 0 ≤ U z) (hq0 : ∀ z, 0 ≤ Q z)
    (hF : μ * (∫ z, U z ∂m) ≤ F^2)
    (test : ∀ η : Ω → ℝ, Continuous η → (∀ z, μ ≤ η z) →
      (∀ z, η z ≤ μ ^ ((3:ℝ)/5)) → (∫ z, η z * U z ∂m) ≤ 2 * F^2 →
      (∫ z, η z * Q z ∂m) ≤ C * F^2)
    {s : Set Ω} (hs : MeasurableSet s) :
    (∫ z, s.indicator Q z ∂m) ≤ C * ((∫ z, s.indicator U z ∂m) + μ ^ (-(3:ℝ)/5) * F^2) := by
  let D := fun z => Q z - C * U z
  have hd : Continuous D := hq.sub (continuous_const.mul hu)
  have hc : (∫ z, s.indicator D z ∂m) ≤ C * (μ ^ (-(3:ℝ)/5) * F^2) := by
    refine indicator_from_continuous hd ?_ hs
    intro θ hθ hθ0 hθ1
    have ht := weight_continuous hm h1 hC hu hq hu0 hq0 hF test θ hθ hθ0 hθ1
    have he : (fun z => θ z * D z) = fun z => θ z * Q z - C * (θ z * U z) := by
      funext z
      rw [show D z = Q z - C * U z from rfl, mul_sub, mul_left_comm (θ z) C]
    rw [he, integral_sub (Spatial.integrable_slice m (hθ.mul hq))
      ((Spatial.integrable_slice m (hθ.mul hu)).const_mul C), integral_const_mul]
    rw [mul_add] at ht
    exact sub_le_iff_le_add'.mpr ht
  have he : s.indicator D = fun z => s.indicator Q z - C * s.indicator U z := by
    funext z
    by_cases hz : z ∈ s
    · simp only [indicator_of_mem hz, D]
    simp only [indicator_of_not_mem hz, mul_zero, sub_zero]
  rw [he, integral_sub ((Spatial.integrable_slice m hq).indicator hs)
    (((Spatial.integrable_slice m hu).indicator hs).const_mul C), integral_const_mul] at hc
  rw [mul_add]
  exact sub_le_iff_le_add'.mp hc

end Cusp.StripNorm
