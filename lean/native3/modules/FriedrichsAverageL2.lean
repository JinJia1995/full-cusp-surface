import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Tactic

/-! A normalized positive kernel averages measure-preserving translates.
The quadratic estimate is proved by Cauchy–Schwarz in the kernel variable
and Tonelli in the space variable. -/

namespace Cusp.LocalConstruction

open MeasureTheory
open scoped ENNReal

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Z} [SFinite μ] [IsProbabilityMeasure ν]

theorem lintegral_sq_average_le (g : Z → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z, g z ∂ν) ^ 2 ≤ ∫⁻ z, (g z) ^ 2 ∂ν := by
  have hc : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hc hg.aemeasurable
    (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
  simp only [Pi.mul_def, mul_one, ENNReal.one_rpow, lintegral_const,
    measure_univ, one_mul] at h
  have h₂ : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := fun a => ENNReal.rpow_two a
  simp only [h₂] at h
  calc
    _ ≤ ((∫⁻ z, (g z) ^ (2 : ℕ) ∂ν) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := pow_le_pow_left' h _
    _ = _ := by rw [← h₂, ← ENNReal.rpow_mul]; norm_num

/-- The domain with measure `μ` can be the entire periodic cylinder.
`shift z` is the measure-preserving translation by the kernel parameter.
A commutator is the case where `F x z` is the symmetrizer difference applied
to the translated field and `C` is the Lipschitz constant times the radius. -/
theorem quadratic_average_translate_le
    (shift : Z → X → X) (v : X → E) (F : X → Z → E) (C : ℝ≥0∞)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ))
    (bound : ∀ x z, ‖F x z‖ₑ ≤ C * ‖v (shift z x)‖ₑ) :
    (∫⁻ x, ‖∫ z, F x z ∂ν‖ₑ ^ (2 : ℕ) ∂μ) ≤
      C ^ (2 : ℕ) * ∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ := by
  have hm : ∀ x, Measurable (fun z => ‖v (shift z x)‖ₑ) := fun x =>
    hj.comp (measurable_const.prodMk measurable_id)
  have hpoint (x : X) : ‖∫ z, F x z ∂ν‖ₑ ^ (2 : ℕ) ≤
      C ^ (2 : ℕ) * ∫⁻ z, ‖v (shift z x)‖ₑ ^ (2 : ℕ) ∂ν := by
    have h := (enorm_integral_le_lintegral_enorm (μ := ν) (F x)).trans (lintegral_mono (bound x))
    rw [lintegral_const_mul _ (hm x)] at h
    exact (pow_le_pow_left' h 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_left' (lintegral_sq_average_le _ (hm x)) _)
  refine (lintegral_mono hpoint).trans_eq ?_
  rw [lintegral_const_mul _ ((hj.pow_const (2 : ℕ)).lintegral_prod_right')]
  rw [lintegral_lintegral_swap (hj.pow_const (2 : ℕ)).aemeasurable]
  have hconst (z : Z) :
      (∫⁻ x, ‖v (shift z x)‖ₑ ^ (2 : ℕ) ∂μ) =
        ∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ := by
    rw [← lintegral_map (hv.pow_const (2 : ℕ)) (hs z).measurable, (hs z).map_eq]
  simp only [hconst, lintegral_const, measure_univ, mul_one]

theorem average_eLpNorm_le
    (shift : Z → X → X) (v : X → E) (F : X → Z → E) (C : ℝ≥0∞)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ))
    (bound : ∀ x z, ‖F x z‖ₑ ≤ C * ‖v (shift z x)‖ₑ) :
    eLpNorm (fun x => ∫ z, F x z ∂ν) 2 μ ≤ C * eLpNorm v 2 μ := by
  have represent (g : X → E) :
      eLpNorm g 2 μ ^ (2 : ℝ) = ∫⁻ x, ‖g x‖ₑ ^ (2 : ℕ) ∂μ := by
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := g) (p := 2) (by norm_num))
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), represent, represent,
    ENNReal.rpow_two]
  exact quadratic_average_translate_le shift v F C hs hj hv bound

theorem average_memLp_two
    (shift : Z → X → X) (v : X → E) (F : X → Z → E) (C : ℝ≥0∞)
    (hC : C < ∞)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ)) (hLp : MemLp v 2 μ)
    (hf : StronglyMeasurable (Function.uncurry F))
    (bound : ∀ x z, ‖F x z‖ₑ ≤ C * ‖v (shift z x)‖ₑ) :
    MemLp (fun x => ∫ z, F x z ∂ν) 2 μ := by
  refine ⟨hf.integral_prod_right.aestronglyMeasurable, ?_⟩
  have h₂ : ∀ a : ℝ≥0∞, a ^ (2 : ℝ) = a ^ (2 : ℕ) := ENNReal.rpow_two
  have two0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have twoTop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two0 twoTop]
  have vFin := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top two0 twoTop).mp hLp.2
  simp only [ENNReal.toReal_ofNat, h₂] at vFin ⊢
  exact (quadratic_average_translate_le shift v F C hs hj hv bound).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top hC) vFin)

theorem squared_commutator_average_le [CompleteSpace E]
    (shift : Z → X → X) (v : X → E) (B : X → E →L[ℝ] E) (c : ℝ)
    (hc : 0 ≤ c)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ))
    (hb : ∀ x z, ‖B (shift z x) - B x‖ ≤ c)
    (i₁ : ∀ x, Integrable (fun z => B (shift z x) (v (shift z x))) ν)
    (i₂ : ∀ x, Integrable (fun z => v (shift z x)) ν) :
    (∫⁻ x, ‖(∫ z, B (shift z x) (v (shift z x)) ∂ν) -
        B x (∫ z, v (shift z x) ∂ν)‖ₑ ^ (2 : ℕ) ∂μ) ≤
      (ENNReal.ofReal c) ^ (2 : ℕ) * ∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ := by
  let F := fun x z => (B (shift z x) - B x) (v (shift z x))
  have eqn (x : X) :
      (∫ z, B (shift z x) (v (shift z x)) ∂ν) - B x (∫ z, v (shift z x) ∂ν) =
        ∫ z, F x z ∂ν := by
    rw [← (B x).integral_comp_comm (i₂ x),
      ← integral_sub (i₁ x) ((B x).integrable_comp (i₂ x))]
    rfl
  simp only [eqn]
  apply quadratic_average_translate_le shift v F _ hs hj hv
  intro x z
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (((B (shift z x) - B x).le_opNorm (v (shift z x))).trans
    (mul_le_mul_of_nonneg_right (hb x z) (norm_nonneg _)))

end Cusp.LocalConstruction

#print axioms Cusp.LocalConstruction.quadratic_average_translate_le

#print axioms Cusp.LocalConstruction.average_memLp_two
#print axioms Cusp.LocalConstruction.squared_commutator_average_le

#print axioms Cusp.LocalConstruction.average_eLpNorm_le
