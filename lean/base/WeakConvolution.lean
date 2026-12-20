import Strip
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Weak differentiation and convolution

Fix the evaluation point x and use the reflected translate z ↦ φ(x-z)
as the test function. Differentiating in z produces a minus sign. This
cancels the sign from integration by parts and transfers the directional
derivative from the smooth kernel to the weak derivative of the field.
-/

namespace Cusp.Cartesian
open Strip MeasureTheory
open scoped ContDiff Convolution

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def WeakPartial (f g : Point n → E) (v : Point n) : Prop :=
  ∀ ψ : Point n → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    (∫ z, ψ z • g z) + (∫ z, (fderiv ℝ ψ z v) • f z) = 0

theorem WeakPartial.convolve {f g : Point n → E} {v : Point n} (weak : WeakPartial f g v)
    (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume)
    (φ : Point n → ℝ) (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (x : Point n) :
    fderiv ℝ (fun p => ∫ y, φ y • f (p-y)) x v = ∫ y, φ y • g (x-y) := by
  let L : ℝ →L[ℝ] E →L[ℝ] E := ContinuousLinearMap.lsmul ℝ ℝ
  let ψ := fun z => φ (x-z)
  have smooth : ContDiff ℝ ∞ ψ := hc.comp (contDiff_const.sub contDiff_id)
  have compact : HasCompactSupport ψ := hk.comp_homeomorph (Homeomorph.subLeft x)
  have deriv (z : Point n) : fderiv ℝ ψ z v = - fderiv ℝ φ (x-z) v := by
    have chain := ((hc.differentiable (by simp) (x-z)).hasFDerivAt.comp z
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_sub x))
    rw [show fderiv ℝ ψ z = _ from chain.fderiv]
    simp
  have ig : Integrable (fun z => ψ z • g z) :=
    hk.convolutionExists_right L.flip hg hc.continuous x
  have idf : Integrable (fun z => fderiv ℝ φ (x-z) v • f z) :=
    (hk.fderiv_apply ℝ v).convolutionExists_right L.flip hf
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const) x
  have balance := weak ψ smooth compact
  simp_rw [deriv, neg_smul] at balance
  have neg : Integrable (fun z => -(fderiv ℝ φ (x-z) v • f z)) := idf.neg
  rw [← integral_add ig neg] at balance
  change fderiv ℝ (φ ⋆[L] f) x v = (φ ⋆[L] g) x
  rw [← convolution_flip L, ← convolution_flip L,
    (hk.hasFDerivAt_convolution_right L.flip hf (hc.of_le (by simp)) x).fderiv,
    convolution_precompR_apply L.flip hf (hk.fderiv ℝ) (hc.continuous_fderiv (by simp))]
  change (∫ z, fderiv ℝ φ (x-z) v • f z) = (∫ z, ψ z • g z)
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← integral_sub ig idf]
  simpa only [sub_eq_add_neg, Pi.neg_apply] using balance

end Cusp.Cartesian
