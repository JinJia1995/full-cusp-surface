import MHDFourCusp.GeneralJetLinear

/-!
# Quadratic Taylor remainder on physical label jets

At a constant state the first variation of the nonlinear jet is the
same physical differential on each of its three entries. The second
label derivative has one extra bilinear term. All bounds below use
only the physical Hessian and the finite-dimensional state tube.
-/

set_option autoImplicit false
set_option maxHeartbeats 440000
noncomputable section
namespace MHDFourCusp.MHD.General.Triple
open Set Filter Topology
open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def constant (u : E) : Triple E := (u,0,0)

theorem linear_bound (L : E →L[ℝ] F) (z : Triple E) : ‖linear L z‖ ≤ ‖L‖ * ‖z‖ := by
  obtain ⟨h₁,h₂,h₃⟩ := norm_le.mp (le_refl ‖z‖)
  exact norm_le.mpr ⟨(L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)),
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _)),
    (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left h₃ (norm_nonneg _))⟩

theorem linear_diff (L : E →L[ℝ] F) (x y : Triple E) (r : ℝ) :
    linear L (x - r • y) = linear L x - r • linear L y := by
  simp [linear]

variable {K : Set E} {f : E → F} {u : E} {w z : Triple E} {D R : ℝ}

theorem remainder (hv : Convex ℝ K)
    (hf : ∀ y ∈ K, DifferentiableAt ℝ f y)
    (hD : 0 ≤ D) (hh : ∀ y ∈ K, ‖fderiv ℝ (fderiv ℝ f) y‖ ≤ D)
    (hl : ∀ y ∈ K, ∀ x ∈ K, ‖fderiv ℝ f y - fderiv ℝ f x‖ ≤ D * ‖y-x‖)
    (hu : u ∈ K) (hw : w.1 ∈ K) (hr : ‖w - constant u‖ ≤ R) :
    ‖map f w - constant (f u) - linear (fderiv ℝ f u) (w - constant u)‖ ≤ 2*D*R^2 := by
  have hR := (norm_nonneg _).trans hr
  rw [norm_le] at hr
  simp only [constant,Prod.fst_sub,Prod.snd_sub,sub_zero] at hr
  have h₀ : ‖f w.1 - f u - fderiv ℝ f u (w.1 - u)‖ ≤ D*R*R := by
    have hs := hv.inter (convex_closedBall u R)
    have bound (y) (hy : y ∈ K ∩ Metric.closedBall u R) :
        ‖fderiv ℝ f y - fderiv ℝ f u‖ ≤ D*R := by
      refine (hl y hy.1 u hu).trans (mul_le_mul_of_nonneg_left ?_ hD)
      rw [← dist_eq_norm]
      exact hy.2
    have h₁ : u ∈ K ∩ Metric.closedBall u R := ⟨hu,Metric.mem_closedBall_self hR⟩
    have h₂ : w.1 ∈ K ∩ Metric.closedBall u R :=
      ⟨hw,by rw [Metric.mem_closedBall,dist_eq_norm]; exact hr.1⟩
    exact (hs.norm_image_sub_le_of_norm_fderiv_le' (fun y hy => hf y hy.1)
      bound h₁ h₂).trans (mul_le_mul_of_nonneg_left hr.1 (by positivity))
  have h₁ (y : E) (hy : ‖y‖ ≤ R) :
      ‖fderiv ℝ f w.1 y - fderiv ℝ f u y‖ ≤ D*R*R := by
    rw [← ContinuousLinearMap.sub_apply]
    exact ((fderiv ℝ f w.1 - fderiv ℝ f u).le_opNorm y).trans
      (mul_le_mul ((hl _ hw _ hu).trans (mul_le_mul_of_nonneg_left hr.1 hD))
        hy (norm_nonneg _) (by positivity))
  have h₂ : ‖fderiv ℝ (fderiv ℝ f) w.1 w.2.1 w.2.1‖ ≤ D*R*R := by
    let L := fderiv ℝ (fderiv ℝ f) w.1
    have hd : ‖L w.2.1‖ ≤ D*R :=
      (L.le_opNorm _).trans (mul_le_mul (hh _ hw) hr.2.1 (norm_nonneg _) hD)
    exact ((L w.2.1).le_opNorm _).trans (mul_le_mul hd hr.2.1 (norm_nonneg _) (by positivity))
  have hm : D*R*R ≤ 2*D*R^2 := by linarith only [mul_nonneg hD (sq_nonneg R)]
  rw [norm_le]
  simp only [map,constant,linear,Prod.fst_sub,Prod.snd_sub,sub_zero]
  refine ⟨h₀.trans hm,(h₁ _ hr.2.1).trans hm,?_⟩
  rw [add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (h₁ _ hr.2.2) h₂).trans_eq (by ring))

end MHDFourCusp.MHD.General.Triple
end
