import AxialDilation
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Change of variables for longitudinal dilation

The derivative is diagonal. Its first entry is c and every other entry
is one, so the volume factor is c in every dimension. For c ≥ 1 this
gives an upper bound by the integral over any set containing the image.
-/
namespace Cusp.Cartesian
open Set MeasureTheory Filter Strip

variable {n : ℕ}

theorem axial_image_integral (P c : ℝ) (hc : 0 < c)
    (K : Set (Point n)) (hK : MeasurableSet K) (f : Point n → ℝ) :
    (∫ y in axial P c '' K, f y) = c * ∫ x in K, f (axial P c x) := by
  let d : Point n := fun i => if i = 0 then c else 1
  let A : Point n →L[ℝ] Point n :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.diagonal d))
  have det : A.det = c := by
    change LinearMap.det (Matrix.toLin' (Matrix.diagonal d)) = c
    rw [LinearMap.det_toLin',Matrix.det_diagonal,Fin.prod_univ_succ]
    simp [d]
  let b : Point n := fun i => if i = 0 then P-c*P else 0
  have affine : (axial P c : Point n → Point n) = fun x => A x + b := by
    funext x i
    change axial P c x i = Matrix.toLin' (Matrix.diagonal d) x i + b i
    rw [Matrix.toLin'_apply,Matrix.mulVec_diagonal]
    by_cases h : i = 0
    · subst i
      simp [d,b]
      ring
    · simp [axial,h,d,b]
  have deriv (x : Point n) (_ : x ∈ K) : HasFDerivWithinAt (axial P c) A K x := by
    rw [affine]
    exact (A.hasFDerivAt.add_const b).hasFDerivWithinAt
  have inj : InjOn (axial P c) K := by
    intro x _ y _ eq
    funext i
    by_cases h : i = 0
    · subst i
      have first := congrFun eq 0
      rw [axial_zero,axial_zero] at first
      exact sub_left_injective (mul_left_cancel₀ hc.ne' (add_left_cancel first))
    · simpa only [axial,if_neg h] using congrFun eq i
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hK
    (f' := fun _ => A) deriv inj f]
  simp only [det,abs_of_pos hc,smul_eq_mul,integral_const_mul]

theorem axial_integral (P c : ℝ) (hc : 1 ≤ c) (K H : Set (Point n))
    (hK : IsCompact K) (hH : IsCompact H) (sub : MapsTo (axial P c) K H)
    (f : Point n → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in K, f (axial P c x)) ≤ ∫ y in H, f y := by
  have nonneg : 0 ≤ ∫ x in K, f (axial P c x) := integral_nonneg fun _ => hn _
  refine (le_mul_of_one_le_left nonneg hc).trans ?_
  rw [← axial_image_integral P c (zero_lt_one.trans_le hc) K hK.measurableSet f]
  exact setIntegral_mono_set (hf.continuousOn.integrableOn_compact hH)
    (Eventually.of_forall hn) (Eventually.of_forall fun _ h => sub.image_subset h)

end Cusp.Cartesian
