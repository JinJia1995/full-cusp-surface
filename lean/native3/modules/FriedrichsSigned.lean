import FriedrichsAverageL2
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Z} [SFinite μ]

/-- Signed Young estimate with a probability density dominating the absolute
kernel. The coefficient `M` is the total absolute mass when the density is
chosen proportional to the absolute value of the kernel. -/
theorem signed_kernel_eLpNorm_le
    (shift : Z → X → X) (v : X → E) (d : Z → ℝ≥0∞) (s : Z → ℝ) (M : ℝ≥0∞)
    (hd : Measurable d) (hdtop : ∀ z, d z < ∞) (hn : ∫⁻ z, d z ∂ν = 1)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ)) (hsnorm : ∀ z, ‖s z‖ₑ ≤ M) :
    eLpNorm (fun x => ∫ z, (d z).toReal • (s z • v (shift z x)) ∂ν) 2 μ
      ≤ M * eLpNorm v 2 μ := by
  haveI : IsProbabilityMeasure (ν.withDensity d) :=
    ⟨by rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]⟩
  simp_rw [← integral_withDensity_eq_integral_toReal_smul hd
    (Filter.Eventually.of_forall hdtop)]
  refine average_eLpNorm_le shift v (fun x z => s z • v (shift z x)) M hs hj hv ?_
  intro x z
  rw [enorm_smul]
  exact mul_le_mul_right' (hsnorm z) _

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.signed_kernel_eLpNorm_le

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Z} [SFinite μ]

/-- Finite absolute mass gives Young's L² bound even for a signed kernel.
In particular, this applies to a directional derivative of a mollifier. -/
theorem signed_translate_young
    (shift : Z → X → X) (v : X → E) (k : Z → ℝ)
    (hk : Measurable k) (hfin : (∫⁻ z, ‖k z‖ₑ ∂ν) < ∞)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ)) :
    eLpNorm (fun x => ∫ z, k z • v (shift z x) ∂ν) 2 μ
      ≤ (∫⁻ z, ‖k z‖ₑ ∂ν) * eLpNorm v 2 μ := by
  let M := ∫⁻ z, ‖k z‖ₑ ∂ν
  change _ ≤ M * _
  have hmeas : Measurable (fun z => ‖k z‖ₑ) := hk.enorm
  by_cases hm : M = 0
  · have hz : ∀ᵐ z ∂ν, ‖k z‖ₑ = 0 :=
      (lintegral_eq_zero_iff' hmeas.aemeasurable).mp hm
    have hi (x : X) : (∫ z, k z • v (shift z x) ∂ν) = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [hz] with z hz
      simp [enorm_eq_zero.mp hz]
    simp [hm, hi]
  have hMt : M ≠ ∞ := ne_of_lt hfin
  let d := fun z => ‖k z‖ₑ / M
  let s := fun z => (k z / |k z|) * M.toReal
  have hd : Measurable d := by
    change Measurable (fun z => ‖k z‖ₑ * M⁻¹)
    exact hmeas.mul_const _
  have hn : ∫⁻ z, d z ∂ν = 1 := by
    change (∫⁻ z, ‖k z‖ₑ * M⁻¹ ∂ν) = 1
    rw [lintegral_mul_const _ hmeas]
    exact ENNReal.mul_inv_cancel hm hMt
  have hdt (z : Z) : d z < ∞ := by
    exact ENNReal.mul_lt_top enorm_lt_top (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr hm))
  have hMpos : 0 < M.toReal := ENNReal.toReal_pos hm hMt
  have hcoeff (z : Z) : abs (k z / |k z|) ≤ 1 := by
    rw [abs_div, abs_abs]
    by_cases h : k z = 0
    · simp [h]
    · rw [div_self (abs_ne_zero.mpr h)]
  have hsnorm (z : Z) : ‖s z‖ₑ ≤ M := by
    calc
      ‖s z‖ₑ = ENNReal.ofReal (|s z|) := by
        rw [← Real.norm_eq_abs, ofReal_norm]
      _ ≤ ENNReal.ofReal M.toReal := by
        apply ENNReal.ofReal_le_ofReal
        rw [show s z = _ from rfl, abs_mul, abs_of_pos hMpos]
        exact (mul_le_mul_of_nonneg_right (hcoeff z) hMpos.le).trans_eq (one_mul _)
      _ = M := ENNReal.ofReal_toReal hMt
  have heq (z : Z) : (d z).toReal * s z = k z := by
    simp only [d, s, ENNReal.toReal_div, toReal_enorm, Real.norm_eq_abs]
    by_cases h : k z = 0
    · simp [h]
    · field_simp [abs_ne_zero.mpr h, ne_of_gt hMpos] ; ring
  have h := signed_kernel_eLpNorm_le shift v d s M hd hdt hn hs hj hv hsnorm
  simpa only [smul_smul, heq] using h

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.signed_translate_young

namespace Cusp.LocalConstruction
open MeasureTheory
open scoped ENNReal

variable {X Z E : Type*} [MeasurableSpace X] [MeasurableSpace Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure X} {ν : Measure Z} [SFinite μ]

theorem signed_translate_memLp [SFinite ν]
    (shift : Z → X → X) (v : X → E) (k : Z → ℝ)
    (hk : Measurable k) (hfin : (∫⁻ z, ‖k z‖ₑ ∂ν) < ∞)
    (hs : ∀ z, MeasurePreserving (shift z) μ μ)
    (hj : Measurable (fun p : X × Z => ‖v (shift p.2 p.1)‖ₑ))
    (hv : Measurable (fun x => ‖v x‖ₑ)) (hp : MemLp v 2 μ)
    (hf : StronglyMeasurable (fun p : X × Z => k p.2 • v (shift p.2 p.1))) :
    MemLp (fun x => ∫ z, k z • v (shift z x) ∂ν) 2 μ := by
  exact ⟨hf.integral_prod_right.aestronglyMeasurable,
    (signed_translate_young shift v k hk hfin hs hj hv).trans_lt
      (ENNReal.mul_lt_top hfin hp.2)⟩

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.signed_translate_memLp
