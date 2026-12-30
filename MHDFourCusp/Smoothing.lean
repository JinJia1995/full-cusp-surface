import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.Linarith

/-!
# Smooth an upper graph without increasing its slope

A compact averaging kernel preserves the height on a slightly smaller
plateau. The slope bound is kept by subtracting the two integrands
before estimating either integral.
-/

set_option autoImplicit false
namespace MHDFourCusp.Smoothing
open MeasureTheory
open scoped ContDiff
noncomputable section

abbrev Kernel := ContDiffBump (0 : ℝ)

variable (φ : Kernel) {f : ℝ → ℝ}

def average (φ : Kernel) (f : ℝ → ℝ) : ℝ → ℝ :=
  convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume

theorem average_eq (x : ℝ) :
    average φ f x = ∫ y, φ.normed volume y * f (x-y) := rfl

theorem smooth (hf : Continuous f) : ContDiff ℝ ∞ (average φ f) :=
  HasCompactSupport.contDiff_convolution_left _ (φ.hasCompactSupport_normed (μ := volume))
    (φ.contDiff_normed (μ := volume)) hf.locallyIntegrable

theorem integrable (hf : Continuous f) (x : ℝ) :
    Integrable (fun y => φ.normed volume y * f (x-y)) volume :=
  (HasCompactSupport.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.hasCompactSupport_normed (μ := volume)) (φ.continuous_normed (μ := volume))
    (hf.locallyIntegrable (μ := volume)) x).integrable

theorem flat {x c : ℝ} (h : ∀ y, |y-x| < φ.rOut → f y = c) :
    average φ f x = c := by
  rw [average_eq]
  calc
    _ = ∫ y, φ.normed volume y * c := by
      apply integral_congr_ae
      filter_upwards with y
      by_cases hn : φ.normed volume y = 0
      · simp [hn]
      have hy : y ∈ Function.support (φ.normed volume) := hn
      rw [φ.support_normed_eq, Metric.mem_ball, Real.dist_eq, sub_zero] at hy
      rw [h (x-y) (by rw [show x-y-x = -y by ring, abs_neg]; exact hy)]
    _ = c := by rw [integral_mul_const, φ.integral_normed, one_mul]

theorem bounds (hf : Continuous f) {a b : ℝ} (h : ∀ z, a ≤ f z ∧ f z ≤ b) (x : ℝ) :
    a ≤ average φ f x ∧ average φ f x ≤ b := by
  have c (r : ℝ) : (∫ y, φ.normed volume y * r) = r := by
    rw [integral_mul_const, φ.integral_normed, one_mul]
  rw [average_eq]
  constructor
  · exact (c a).ge.trans (integral_mono ((φ.integrable_normed (μ := volume)).mul_const a)
      (integrable φ hf x) (fun y => mul_le_mul_of_nonneg_left (h _).1 (φ.nonneg_normed y)))
  · exact (integral_mono (integrable φ hf x) ((φ.integrable_normed (μ := volume)).mul_const b)
      (fun y => mul_le_mul_of_nonneg_left (h _).2 (φ.nonneg_normed y))).trans_eq (c b)

theorem slope (hf : Continuous f) {L : ℝ} (h : ∀ x z, f x - f z ≤ L * |x-z|) (x z : ℝ) :
    average φ f x - average φ f z ≤ L * |x-z| := by
  rw [average_eq, average_eq, ← integral_sub (integrable φ hf x) (integrable φ hf z)]
  refine (integral_mono ((integrable φ hf x).sub (integrable φ hf z))
    ((φ.integrable_normed (μ := volume)).mul_const (L * |x-z|)) ?_).trans_eq ?_
  · intro y
    simp only [Pi.sub_apply, ← mul_sub]
    apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed y)
    simpa only [sub_sub_sub_cancel_right] using h (x-y) (z-y)
  · rw [integral_mul_const, φ.integral_normed, one_mul]

end
end MHDFourCusp.Smoothing
