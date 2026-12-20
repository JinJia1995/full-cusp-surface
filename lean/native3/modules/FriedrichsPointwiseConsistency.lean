import FriedrichsActualKernels
import FriedrichsCylinderSection
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip Cusp.Chain
open scoped ContDiff NNReal
noncomputable section

variable {p q r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E]
local notation "ax" => (fun j : Fin 3 => (Pi.single j 1 : Point 2))

omit [MeasurableSpace E] [BorelSpace E] in
/-- Spatial consistency on the whole cylinder from the actual
support radius and the unit mass of the smoother. -/
theorem repoKernel_pointwise_consistency (hr : 0 < r) (i : ℕ)
    (u : Cylinder3 p q → E) (L : ℝ≥0) (hL : LipschitzWith L (u ∘ cover3))
    (z : Point 2) :
    ‖coveredKernel (Cusp.Cartesian.kernel hr i) u (cover3 z) - u (cover3 z)‖ ≤
      (L : ℝ)*(Cusp.Cartesian.smoothingBump 2 hr i).rOut := by
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let G := fun y => (u ∘ cover3) (z-y) - (u ∘ cover3) z
  have hk : Continuous k := b.continuous_normed
  have hkc : HasCompactSupport k := b.hasCompactSupport_normed
  have hG : Continuous G := (hL.continuous.comp (continuous_const.sub continuous_id)).sub continuous_const
  have hF : Integrable (fun y => k y • (u ∘ cover3) (z-y)) :=
    (hk.smul (hL.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (hkc.smul_right)
  have hC : Integrable (fun y => k y • (u ∘ cover3) z) :=
    (hk.integrable_of_hasCompactSupport hkc).smul_const _
  have hm : (∫ y, k y) = 1 := b.integral_normed
  have hsplit : coveredKernel k u (cover3 z) - u (cover3 z) = ∫ y, k y • G y := by
    rw [coveredKernel_pullback]
    simp_rw [G,smul_sub]
    rw [integral_sub hF hC,integral_smul_const,hm,one_smul]
    rfl
  rw [hsplit]
  have hmajor (y : Point 2) : ‖k y • G y‖ ≤ ((L:ℝ)*b.rOut)*k y := by
    by_cases hy : y ∈ tsupport k
    · have hkpos : 0 ≤ k y := b.nonneg_normed y
      have hy' : ‖y‖ ≤ b.rOut := by
        change y ∈ tsupport (b.normed volume) at hy
        rw [ContDiffBump.tsupport_normed_eq,Metric.mem_closedBall,dist_zero_right] at hy
        exact hy
      have hdiff : ‖G y‖ ≤ (L:ℝ)*‖y‖ := by
        have h := hL.dist_le_mul (z-y) z
        simpa only [G,dist_eq_norm,sub_sub_cancel_left,norm_neg] using h
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hkpos,mul_comm _ (k y)]
      exact mul_le_mul_of_nonneg_left (hdiff.trans (mul_le_mul_of_nonneg_left hy' L.2))
        hkpos
    · rw [image_eq_zero_of_nmem_tsupport hy,zero_smul,norm_zero,mul_zero]
  calc
    _ ≤ ∫ y, ‖k y • G y‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, ((L:ℝ)*b.rOut)*k y := by
      have hi : Integrable (fun y => k y • G y) :=
        (hk.smul hG).integrable_of_hasCompactSupport (hkc.smul_right)
      exact integral_mono hi.norm ((hk.integrable_of_hasCompactSupport hkc).const_mul _) hmajor
    _ = _ := by rw [integral_const_mul,hm,mul_one]

variable [Fact (0 < p)] [Fact (0 < q)]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem cylinder_lift_lipschitz_of_axis (u : Cylinder3 p q → E)
    (hu : ContDiff ℝ ∞ (u ∘ cover3))
    (M : ℝ≥0) (hM : ∀ j x, ‖cylinderJet ax [j] u x‖ ≤ M) :
    LipschitzWith (3*M) (u ∘ cover3) := by
  refine lipschitzWith_of_nnnorm_fderiv_le (hu.differentiable (by simp)) (fun z => ?_)
  apply ContinuousLinearMap.opNNNorm_le_bound _ _ (fun d => ?_)
  have hd : (∑ j : Fin 3, d j • ax j) = d := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    simp [mul_ite]
  have hf (j : Fin 3) : ‖fderiv ℝ (u ∘ cover3) z (ax j)‖ ≤ M := by
    have h := hM j (cover3 z)
    rw [cylinderJet_cover3] at h
    exact h
  calc
    ‖fderiv ℝ (u ∘ cover3) z d‖ ≤
        ∑ j : Fin 3, ‖d j • fderiv ℝ (u ∘ cover3) z (ax j)‖ := by
      conv_lhs => rw [← hd,map_sum]
      simpa only [map_smul] using norm_sum_le Finset.univ
        (fun j => fderiv ℝ (u ∘ cover3) z (d j • ax j))
    _ ≤ ∑ _j : Fin 3, ‖d‖*(M:ℝ) := Finset.sum_le_sum (fun j _ => by
      rw [norm_smul]
      exact mul_le_mul (norm_le_pi_norm d j) (hf j) (norm_nonneg _) (norm_nonneg _))
    _ = ((3*M : ℝ≥0) : ℝ)*‖d‖ := by simp [Finset.sum_const,nsmul_eq_mul]; ring

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernel_pointwise_consistency
#print axioms Cusp.LocalConstruction.cylinder_lift_lipschitz_of_axis
