import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Integration in the formula for the characteristic spacing

We differentiate over a fixed interval. The required domination is
local in the parameter and follows by compactness. The induction works
for vector-valued integrands since the differentiated integral takes
values in a space of linear maps.
-/

set_option autoImplicit false

namespace MHDFourCusp.PlaneFlow
open MeasureTheory Filter Set Topology
open scoped ContDiff
noncomputable section

section Parameter

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def average (H : E × ℝ → F) (x : E) := ∫ s in (0:ℝ)..1, H (x,s)

omit [NormedSpace ℝ E] in
theorem continuous_average {H : E × ℝ → F} (h : Continuous H) : Continuous (average H) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn h.continuousOn
  unfold average
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply continuousAt_of_dominated (F := fun y s => H (y,s)) (bound := fun _ => C)
  · exact Eventually.of_forall fun y =>
      (h.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC (y,t) ⟨hy,Ioc_subset_Icc_self ht⟩
  · exact continuous_const.integrableOn_Ioc
  · exact Eventually.of_forall fun s => (h.comp (continuous_id.prodMk continuous_const)).continuousAt

def parameterDerivative (H : E × ℝ → F) (y : E × ℝ) : E →L[ℝ] F :=
  (fderiv ℝ H y).comp (ContinuousLinearMap.inl ℝ E ℝ)

theorem derivative_average {H : E × ℝ → F} (h : ContDiff ℝ 1 H) (x : E) :
    HasFDerivAt (average H) (average (parameterDerivative H) x) x := by
  have hd : Continuous (parameterDerivative H) :=
    (h.continuous_fderiv le_rfl).clm_comp continuous_const
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x 1).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    |>.exists_bound_of_continuousOn hd.continuousOn
  have hf : ∀ s y, HasFDerivAt (fun w => H (w,s)) (parameterDerivative H (y,s)) y := by
    intro s y
    exact ((h.differentiable le_rfl) (y,s)).hasFDerivAt.comp y
      ((hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const s y))
  unfold average
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y s => H (y,s)) (F' := fun y s => parameterDerivative H (y,s)) (bound := fun _ => C) zero_lt_one
  · exact Eventually.of_forall fun y =>
      (h.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (h.continuous.comp (continuous_const.prodMk continuous_id)).integrableOn_Ioc
  · exact (hd.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht y hy
    exact hC (y,t) ⟨Metric.ball_subset_closedBall hy,Ioc_subset_Icc_self ht⟩
  · exact continuous_const.integrableOn_Ioc
  · exact Eventually.of_forall fun s y _ => hf s y

theorem smooth_average {n : ℕ} {H : E × ℝ → F} (h : ContDiff ℝ n H) :
    ContDiff ℝ n (average H) := by
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_average h.continuous
  | succ n ih =>
    rw [Nat.cast_succ] at h ⊢
    have hd := derivative_average (h.of_le (by simp))
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun x => (hd x).differentiableAt, by simp, ?_⟩
    rw [show fderiv ℝ (average H) = average (parameterDerivative H) from
      funext fun x => (hd x).fderiv]
    exact ih ((h.fderiv_right le_rfl).clm_comp contDiff_const)

end Parameter

/-- The time variable comes first. -/
abbrev Point := ℝ × ℝ
abbrev Scalar := Point → ℝ

def primitive (H : Scalar) (z : Point) := ∫ s in (0:ℝ)..z.1, H (s,z.2)

theorem primitive_eq (H : Scalar) :
    primitive H = fun z => z.1 * average (fun q : Point × ℝ => H (q.1.1 * q.2, q.1.2)) z := by
  funext z
  simpa only [smul_eq_mul, mul_zero, mul_one, primitive, average] using
    (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun s => H (s,z.2)) z.1).symm

theorem continuous_primitive {H : Scalar} (h : Continuous H) : Continuous (primitive H) := by
  rw [primitive_eq]
  exact continuous_fst.mul (continuous_average
    (h.comp ((continuous_fst.fst.mul continuous_snd).prodMk continuous_fst.snd)))

theorem smooth_primitive {H : Scalar} {n : ℕ} (h : ContDiff ℝ n H) :
    ContDiff ℝ n (primitive H) := by
  rw [primitive_eq]
  exact contDiff_fst.mul (smooth_average
    (h.comp (((contDiff_fst.fst).mul contDiff_snd).prodMk contDiff_fst.snd)))

end
end MHDFourCusp.PlaneFlow

