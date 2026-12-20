import FriedrichsScale
import FriedrichsActualKernels

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem compactKernelCLM_norm_bound (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (u : L2Cylinder p q E) :
    ‖compactKernelCLM k hk hc hs u‖ ≤ (∫ z, ‖k z‖) * ‖u‖ := by
  rw [integral_norm_eq_lintegral_enorm hk.aestronglyMeasurable]
  exact kernelLpMap_bound k hk.measurable (hk.integrable_of_hasCompactSupport hc).2
    (hk.memLp_of_hasCompactSupport hc)
    (fun z hz => image_eq_zero_of_nmem_tsupport (fun h'z : z ∈ tsupport k => hz (hs h'z))) u

theorem repoKernelCLM_contraction (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : L2Cylinder p q E) : ‖repoKernelCLM hr i hp hq u‖ ≤ ‖u‖ := by
  unfold repoKernelCLM
  apply (compactKernelCLM_norm_bound _ _ _ _ _).trans
  simp_rw [Real.norm_eq_abs, abs_of_nonneg ((Cusp.Cartesian.smoothingBump 2 hr i).nonneg_normed _)]
  rw [(Cusp.Cartesian.smoothingBump 2 hr i).integral_normed, one_mul]

theorem repoDerivativeCLM_scaled_bound
    (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (v : Point 2) (u : L2Cylinder p q E) :
    ‖repoDerivativeCLM hr i hp hq v u‖ ≤
      ((∫ z : Point 2, ‖fderiv ℝ (scaleKernel 2 1 one_pos) z v‖) /
        (Cusp.Cartesian.smoothingBump 2 hr i).rOut) * ‖u‖ := by
  unfold repoDerivativeCLM
  apply (compactKernelCLM_norm_bound _ _ _ _ _).trans
  rw [repoKernel_scale, scaleKernel_deriv_L1]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernelCLM_contraction
#print axioms Cusp.LocalConstruction.repoDerivativeCLM_scaled_bound
