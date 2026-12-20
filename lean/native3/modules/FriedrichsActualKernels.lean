import FriedrichsLpOperator
import SobolevMollifier
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.LocallyIntegrable

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def compactKernelCLM (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  kernelLpCLM k hk.measurable (hk.integrable_of_hasCompactSupport hc).2
    (hk.memLp_of_hasCompactSupport hc) (fun z hx => image_eq_zero_of_nmem_tsupport (fun hz : z ∈ tsupport k => hx (hs hz)))

omit [Fact (0 < p)] [Fact (0 < q)] in
theorem repoKernel_tsupport_cell (hr : 0 < r) (i : ℕ)
    (hp : r ≤ p / 2) (hq : r ≤ q / 2) :
    tsupport (Cusp.Cartesian.kernel (n := 2) hr i) ⊆ kernelCell p q := by
  change tsupport ((Cusp.Cartesian.smoothingBump 2 hr i).normed volume) ⊆ _
  rw [ContDiffBump.tsupport_normed_eq]
  intro z hz
  have hzn : ‖z‖ ≤ r := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact hz.trans (min_le_left _ _)
  change z 0 ∈ univ ∧ z 1 ∈ Icc (-p / 2) (p / 2) ∧ z 2 ∈ Icc (-q / 2) (q / 2)
  have h1 : |z 1| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 1
  have h2 : |z 2| ≤ ‖z‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm z 2
  rw [neg_div, neg_div]
  exact ⟨mem_univ _, mem_Icc.mpr (abs_le.mp (h1.trans (hzn.trans hp))),
    mem_Icc.mpr (abs_le.mp (h2.trans (hzn.trans hq)))⟩

def repoKernelCLM (hr : 0 < r) (i : ℕ) (hp : r ≤ p / 2) (hq : r ≤ q / 2) :
    L2Cylinder p q E →L[ℝ] L2Cylinder p q E :=
  compactKernelCLM _ ((Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed (n := (⊤ : ℕ∞))).continuous
    (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
    (repoKernel_tsupport_cell hr i hp hq)

def repoDerivativeCLM (hr : 0 < r) (i : ℕ) (hp : r ≤ p / 2) (hq : r ≤ q / 2)
    (v : Point 2) : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := by
  let k := Cusp.Cartesian.kernel (n := 2) hr i
  have hs : ContDiff ℝ ∞ k := (Cusp.Cartesian.smoothingBump 2 hr i).contDiff_normed
  have hc : HasCompactSupport k := (Cusp.Cartesian.smoothingBump 2 hr i).hasCompactSupport_normed
  have hdf : Continuous (fderiv ℝ k) := hs.continuous_fderiv (by simp)
  refine compactKernelCLM (fun x => fderiv ℝ k x v) (hdf.clm_apply continuous_const)
    (hc.fderiv_apply ℝ v) ?_
  apply Subset.trans _ (repoKernel_tsupport_cell hr i hp hq)
  refine closure_minimal ?_ isClosed_closure
  intro z hz
  by_contra h
  have h0 := fderiv_of_not_mem_tsupport (𝕜 := ℝ) h
  exact hz (congrArg (fun D : Point 2 →L[ℝ] ℝ => D v) h0)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem compactKernel_pointwise_norm (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (u : L2Cylinder p q E) (x : Cylinder3 p q) :
    ‖coveredKernel k u x‖ ≤
      (eLpNorm k 2 (volume.restrict (kernelCell p q))).toReal * ‖u‖ := by
  have hmem : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    hk.memLp_of_hasCompactSupport hc
  have h := coveredKernel_pointwise k u hk.measurable (Lp.stronglyMeasurable u)
    (fun z hz => image_eq_zero_of_nmem_tsupport (fun h'z : z ∈ tsupport k => hz (hs h'z))) x
  have h' := ENNReal.toReal_mono (ENNReal.mul_lt_top hmem.2 (Lp.eLpNorm_lt_top u)).ne h
  simpa only [toReal_enorm, ENNReal.toReal_mul, ← Lp.norm_def] using h'

theorem compactKernel_ae (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (u : L2Cylinder p q E) :
    ⇑(compactKernelCLM k hk hc hs u) =ᵐ[volume] coveredKernel k u := by
  change ((coveredKernel_memLp k u hk.measurable (hk.integrable_of_hasCompactSupport hc).2
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u)).toLp _) =ᵐ[volume] _
  exact (coveredKernel_memLp k u hk.measurable (hk.integrable_of_hasCompactSupport hc).2
    (Lp.stronglyMeasurable u).measurable (Lp.memLp u)).coeFn_toLp

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.repoKernelCLM
#print axioms Cusp.LocalConstruction.repoDerivativeCLM
#print axioms Cusp.LocalConstruction.compactKernel_pointwise_norm
#print axioms Cusp.LocalConstruction.compactKernel_ae
