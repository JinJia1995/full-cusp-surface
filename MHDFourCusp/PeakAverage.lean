import MHDFourCusp.PeakFamily

/-!
# A uniform Lipschitz estimate for crossing integrals on a fixed interval
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

abbrev Args := ℝ × ℝ × ℝ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]

theorem smooth_bound {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (a : E) (R : ℝ) :
    ∃ K > (0:ℝ), ∀ x ∈ Metric.closedBall a R, ∀ y ∈ Metric.closedBall a R,
      |f y - f x| ≤ K * dist y x := by
  obtain ⟨C,h⟩ := (isCompact_closedBall a R).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by simp)).continuousOn
  refine ⟨max C 1,lt_max_of_lt_right zero_lt_one,?_⟩
  intro x hx y hy
  rw [← Real.norm_eq_abs,dist_eq_norm]
  exact Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ => hf.differentiable (by simp) x) (fun z hz => (h z hz).trans (le_max_left _ _))
    (convex_closedBall a R) hx hy

theorem average_bound {f : ℝ × E → ℝ} (hf : ContDiff ℝ ∞ f) (p : E) {R : ℝ} (hr : 0 ≤ R) :
    ∃ K > (0:ℝ), ∀ z, dist z p ≤ R →
      |(∫ s in (0:ℝ)..3, f (s,z)) - (∫ s in (0:ℝ)..3, f (s,p))| ≤ K*dist z p := by
  obtain ⟨C,hC,lip⟩ := smooth_bound hf (0,p) (3+R)
  have cont (z : E) : Continuous (fun s => f (s,z)) :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  refine ⟨3*C,by positivity,?_⟩
  intro z hz
  rw [← intervalIntegral.integral_sub ((cont z).intervalIntegrable 0 3)
    ((cont p).intervalIntegrable 0 3),← Real.norm_eq_abs,
    show 3*C*dist z p = C*dist z p * |(3:ℝ)-0| by norm_num; ring]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro s hs
  rw [uIoc_of_le (by norm_num : (0:ℝ) ≤ 3)] at hs
  have hh (w : E) (hw : dist w p ≤ R) : (s,w) ∈ Metric.closedBall ((0:ℝ),p) (3+R) := by
    rw [Metric.mem_closedBall,Prod.dist_eq,Real.dist_eq,sub_zero,abs_of_pos hs.1]
    exact max_le (by linarith only [hs.2,hr]) (by linarith only [hw])
  have h := lip (s,p) (hh p (by simpa using hr)) (s,z) (hh z hz)
  rwa [Prod.dist_eq,dist_self,max_eq_right dist_nonneg,← Real.norm_eq_abs] at h

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.smooth_bound
#print axioms MHDFourCusp.MHD.General.OnePeak.average_bound
