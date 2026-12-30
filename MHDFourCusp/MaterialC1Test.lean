import MHDFourCusp.MaterialC1Flux
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Local integration by parts for continuous first jets

Use a fixed unit ball in the four-dimensional space of offsets.
The test is compact, while the physical field is required to be
regular only near the sampled ball.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7200
noncomputable section
namespace MHDFourCusp.MHD.Divergence.Average
open MeasureTheory Filter Set Topology Function
open scoped ContDiff

def K : Set Point := Metric.closedBall 0 1

theorem compact : IsCompact K := isCompact_closedBall _ _
theorem measurable : MeasurableSet K := Metric.isClosed_closedBall.measurableSet

def pulse : ContDiffBump (0 : Point) := ⟨1/2,1,by norm_num,by norm_num⟩
def ψ : Scalar := pulse.normed volume

theorem test_smooth : ContDiff ℝ 2 ψ := pulse.contDiff_normed
theorem test_pos (y) : 0 ≤ ψ y := pulse.nonneg_normed y

theorem test_support : tsupport ψ ⊆ K := by
  rw [ψ,pulse.tsupport_normed_eq]
  exact Subset.rfl

theorem mass : (∫ y in K, ψ y) = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · exact pulse.integral_normed
  intro y hy
  exact (not_mem_tsupport_iff_eventuallyEq.mp (mt (@test_support y) hy)).eq_of_nhds

theorem dtest (v : Point) : ContDiff ℝ 1 (D v ψ) :=
  (test_smooth.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const

theorem dsupp (v : Point) : tsupport (D v ψ) ⊆ K := by
  apply closure_minimal _ (show IsClosed K from Metric.isClosed_closedBall)
  intro y hy
  by_contra h
  apply hy
  rw [D,fderiv_of_not_mem_tsupport ℝ (mt (@test_support y) h)]
  rfl

theorem zero_diff (F : Scalar) (reg : ContDiff ℝ 1 F) (supp : tsupport F ⊆ K) (e : Point) :
    (∫ y in K, D e F y) = 0 := by
  have hc := HasCompactSupport.of_support_subset_isCompact compact
    ((subset_tsupport F).trans supp)
  have hF : Integrable F := reg.continuous.integrable_of_hasCompactSupport hc
  have hd : Integrable (D e F) :=
    ((reg.continuous_fderiv le_rfl).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ e)
  have ht := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Point => (1:ℝ)) (g := F) (v := e)
    (by simp) (by simpa only [one_mul] using hd) (by simpa using hF)
    (differentiable_const _) (reg.differentiable le_rfl)
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · simpa [D] using ht
  intro y hy
  rw [D,fderiv_of_not_mem_tsupport ℝ (mt (@supp y) hy)]
  rfl

def sample (p : Point) (r : ℝ) (y : Point) := p + r • y

theorem sample_smooth (p : Point) (r : ℝ) : ContDiff ℝ 1 (sample p r) :=
  contDiff_const.add (contDiff_const.smul contDiff_id)

theorem sample_dist (p : Point) {r : ℝ} (hr : 0 ≤ r) {y} (hy : y ∈ K) :
    dist (sample p r y) p ≤ r := by
  have hy' : ‖y‖ ≤ 1 := by simpa only [dist_zero_right] using Metric.mem_closedBall.mp hy
  rw [sample,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  exact mul_le_of_le_one_right hr hy'

theorem sample_D {p : Point} {r : ℝ} {y e} {g : Scalar} (reg : DifferentiableAt ℝ g (sample p r y)) :
    D e (g ∘ sample p r) y = r*D e g (sample p r y) := by
  have step := ((hasFDerivAt_id (𝕜 := ℝ) y).const_smul r).const_add p
  have h := reg.hasFDerivAt.comp y step
  rw [D,show fderiv ℝ (g ∘ sample p r) y = _ from h.fderiv]
  change fderiv ℝ g (sample p r y) (r • e) = _
  rw [map_smul,smul_eq_mul]
  rfl

theorem D_cont {g : Scalar} {z : Point} (reg : ContDiffAt ℝ 1 g z) (e : Point) :
    ContinuousAt (D e g) z :=
  ((reg.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const).continuousAt

theorem local_parts (p : Point) (r : ℝ) (e : Point) {f g : Scalar}
    (hf : ContDiff ℝ 1 f) (supp : tsupport f ⊆ K)
    (reg : ∀ y ∈ K, ContDiffAt ℝ 1 g (sample p r y)) :
    (∫ y in K, D e f y * g (sample p r y)) =
      -r * ∫ y in K, f y * D e g (sample p r y) := by
  let a := sample p r
  let F := fun y => f y * g (a y)
  have smooth : ContDiff ℝ 1 F := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ K
    · exact hf.contDiffAt.mul ((reg y hy).comp y (sample_smooth _ _).contDiffAt)
    have eq : F =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [not_mem_tsupport_iff_eventuallyEq.mp (mt (@supp y) hy)] with z hz
      simp only [F,hz,Pi.zero_apply,zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq eq
  have supported : tsupport F ⊆ K := (tsupport_mul_subset_left
    (f := f) (g := g ∘ a)).trans supp
  have da : Continuous a := (sample_smooth _ _).continuous
  have ih : IntegrableOn (fun y => D e f y * g (a y)) K := by
    apply ContinuousOn.integrableOn_compact compact
    intro y hy
    exact ((D_cont hf.contDiffAt e).mul ((reg y hy).continuousAt.comp da.continuousAt)).continuousWithinAt
  have ig : IntegrableOn (fun y => f y * D e g (a y)) K := by
    apply ContinuousOn.integrableOn_compact compact
    intro y hy
    exact (hf.continuous.continuousAt.mul ((D_cont (reg y hy) e).comp da.continuousAt)).continuousWithinAt
  have id : (∫ y in K, D e F y) =
      ∫ y in K, D e f y*g (a y) + r*(f y*D e g (a y)) := by
    refine setIntegral_congr_fun measurable fun y hy => ?_
    change D e (fun z => f z * (g ∘ sample p r) z) y = _
    have diff := (reg y hy).differentiableAt le_rfl
    rw [D_mul (hf.differentiable le_rfl y)
      (diff.comp y ((sample_smooth _ _).differentiable le_rfl y)),sample_D diff]
    simp only [comp_apply,a]
    ring
  rw [zero_diff F smooth supported,integral_add ih (ig.const_mul r),integral_const_mul] at id
  change (∫ y in K, D e f y*g (a y)) = -r * ∫ y in K, f y*D e g (a y)
  linarith only [id]

end MHDFourCusp.MHD.Divergence.Average
end
#print axioms MHDFourCusp.MHD.Divergence.Average.local_parts
