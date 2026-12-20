import Strip
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The square of a convolution average

Let a be the norm of the average at a fixed point. Multiply the
inequality 2ab ≤ a² + b² by the kernel and integrate with b equal to
the norm of the translated function. The term a² has coefficient one
because the kernel has mass one. Integrating the resulting estimate
over space gives the L² bound, also on any smaller set.
-/
namespace Cusp.Cartesian
open MeasureTheory Strip ContinuousLinearMap Filter

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convolution_square (φ : Point n → ℝ) (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hn : ∀ x, 0 ≤ φ x) (mass : (∫ x, φ x) = 1)
    (g : Point n → E) (hl : LocallyIntegrable g volume)
    (hs : LocallyIntegrable (fun x => ‖g x‖^2) volume) (x : Point n) :
    ‖∫ y, φ y • g (x-y)‖^2 ≤ ∫ y, φ y * ‖g (x-y)‖^2 := by
  let u := fun y => φ y • g (x-y)
  let a := ‖∫ y, u y‖
  have ha : 0 ≤ a := norm_nonneg _
  have hi : Integrable φ volume := hc.integrable_of_hasCompactSupport hk
  have hu : Integrable u volume :=
    hk.convolutionExists_left (lsmul ℝ ℝ (E := E)) hc hl x
  have hv : Integrable (fun y => φ y * ‖g (x-y)‖^2) volume :=
    hk.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hc hs x
  have point (y) : 2*a*‖u y‖ ≤ φ y*a^2 + φ y*‖g (x-y)‖^2 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (hn y)]
    linarith only [mul_nonneg (hn y) (sq_nonneg (a - ‖g (x-y)‖))]
  have bound := integral_mono (hu.norm.const_mul (2*a)) ((hi.mul_const (a^2)).add hv) point
  simp only [Pi.add_apply] at bound
  rw [integral_const_mul,integral_add (hi.mul_const (a^2)) hv,integral_mul_const,mass,one_mul]
    at bound
  have avg : a ≤ ∫ y, ‖u y‖ := norm_integral_le_integral_norm u
  have lower := mul_le_mul_of_nonneg_left avg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ha)
  change a^2 ≤ _
  linarith only [lower,bound]

theorem convolution_square_control (φ : Point n → ℝ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (mass : (∫ x, φ x) = 1)
    (g : Point n → E) (hl : LocallyIntegrable g volume)
    (hs : Integrable (fun x => ‖g x‖^2) volume) (Q : Set (Point n)) :
    Integrable (fun x => ‖∫ y, φ y • g (x-y)‖^2) volume ∧
      (∫ x in Q, ‖∫ y, φ y • g (x-y)‖^2) ≤ ∫ x, ‖g x‖^2 := by
  let F := fun x => ∫ y, φ y • g (x-y)
  let G := fun x => ∫ y, φ y * ‖g (x-y)‖^2
  have hi : Integrable φ volume := hc.integrable_of_hasCompactSupport hk
  have hj : Integrable G volume := hi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hs
  have same : (∫ x, G x) = ∫ x, ‖g x‖^2 := by
    have eq := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hi hs
    rw [mass] at eq
    exact eq.trans (one_mul _)
  have cont : Continuous F := hk.continuous_convolution_left (lsmul ℝ ℝ (E := E)) hc hl
  have bound (x) : ‖F x‖^2 ≤ G x :=
    convolution_square φ hc hk hn mass g hl hs.locallyIntegrable x
  have finite : Integrable (fun x => ‖F x‖^2) volume := by
    refine hj.mono' (cont.norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact bound x
  refine ⟨finite,?_⟩
  have sub := setIntegral_le_integral (s := Q) finite (Eventually.of_forall fun x => sq_nonneg _)
  exact sub.trans ((integral_mono finite hj bound).trans_eq same)

theorem convolution_square_integral (φ : Point n → ℝ) (hc : Continuous φ)
    (hk : HasCompactSupport φ) (hn : ∀ x, 0 ≤ φ x) (mass : (∫ x, φ x) = 1)
    (g : Point n → E) (hg : MemLp g 2 volume) (Q : Set (Point n)) :
    (∫ x in Q, ‖∫ y, φ y • g (x-y)‖^2) ≤ ∫ x, ‖g x‖^2 := by
  have hs : Integrable (fun x => ‖g x‖^2) volume := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using
      hg.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  exact (convolution_square_control φ hc hk hn mass g
    (hg.locallyIntegrable (by norm_num)) hs Q).2

end Cusp.Cartesian
