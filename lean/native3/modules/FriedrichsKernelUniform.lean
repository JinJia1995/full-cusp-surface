import FriedrichsScaledOperator
import FriedrichsPointwiseLipschitz

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal
set_option maxHeartbeats 1000000
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The actual mass-one smoother does not increase pointwise uniform
bounds. A bound on an L² representative a.e. is sufficient. -/
theorem repoKernel_uniform_bound (hr : 0 < r) (i : ℕ)
    (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : L2Cylinder p q E)
    {M : ℝ} (hM : ∀ᵐ x ∂volume, ‖u x‖ ≤ M)
    (x : Cylinder3 p q) :
    ‖coveredKernel (Cusp.Cartesian.kernel hr i) u x‖ ≤ M := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  let m := (volume : Measure (Point 2)).restrict (kernelCell p q)
  have hkn (z) : 0 ≤ k z := (Cusp.Cartesian.smoothingBump 2 hr i).nonneg_normed z
  have hkc : Continuous k :=
    ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
  have hks : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hz : ∀ z ∉ kernelCell p q, k z = 0 := fun z hz =>
    image_eq_zero_of_nmem_tsupport (fun h => hz (repoKernel_tsupport_cell hr i hp hq h))
  have hki : Integrable k m := (hkc.integrable_of_hasCompactSupport hks).restrict
  have hvi : Integrable (fun z => k z • u (x-cover3 z)) m :=
    kernel_cell_integrable k (hkc.memLp_of_hasCompactSupport hks) u x
  have hb : ∀ᵐ z ∂m, ‖u (x-cover3 z)‖ ≤ M :=
    (covered_shift_preserves x).quasiMeasurePreserving.ae hM
  have hm : (∫ z, k z ∂m) = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hz).trans
      (Cusp.Cartesian.smoothingBump 2 hr i).integral_normed
  change ‖∫ z, k z • u (x-cover3 z)‖ ≤ M
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := kernelCell p q) (fun z hz' => show k z • u (x-cover3 z) = 0 by rw [hz z hz', zero_smul])]
  calc
    _ ≤ ∫ z, ‖k z • u (x-cover3 z)‖ ∂m := norm_integral_le_integral_norm _
    _ ≤ ∫ z, M * k z ∂m := integral_mono_ae hvi.norm (hki.const_mul M) (by
      filter_upwards [hb] with z h
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hkn z), mul_comm M]
      exact mul_le_mul_of_nonneg_left h (hkn z))
    _ = M := by rw [integral_const_mul, hm, mul_one]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernel_uniform_bound
