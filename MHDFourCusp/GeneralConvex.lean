import MHDFourCusp.GeneralRegionalCosts
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Convex compact tubes and uniform Taylor bounds

The allowed field backgrounds form an affine segment. Its closed
thickening stays convex, so a single bound on physical state
derivatives controls differences between all allowed states.
-/

set_option autoImplicit false
set_option maxHeartbeats 420000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open scoped ContDiff

theorem backgrounds_convex : Convex ℝ (background '' fields) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ a b ha hb hab
  refine ⟨a*x+b*y,convex_Icc _ _ hx hy ha hb hab,?_⟩
  have e : a • rest + b • rest = rest := by rw [← add_smul,hab,one_smul]
  have e' : a*(x-1) + b*(y-1) = a*x + b*y - 1 := by linarith only [hab]
  unfold background
  rw [smul_add a rest,smul_add b rest,add_add_add_comm (a • rest),e,
    smul_smul,smul_smul,← add_smul,e']

theorem convex_tube :
    ∃ r > (0:ℝ), IsCompact (Metric.cthickening r (background '' fields)) ∧
      Convex ℝ (Metric.cthickening r (background '' fields)) ∧
      Metric.cthickening r (background '' fields) ⊆ zone ∧
      ∀ b ∈ fields, Metric.closedBall (background b) r ⊆
        Metric.cthickening r (background '' fields) := by
  obtain ⟨r,hr,hk,hz,_⟩ := uniform_zone
  exact ⟨r,hr,hk,backgrounds_convex.cthickening r,hz,fun b hb =>
    Metric.closedBall_subset_cthickening (mem_image_of_mem background hb) r⟩

variable {K : Set State} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem smooth_cost (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique)
    {f : State → E} (h : ∀ u ∈ oblique, ContDiffAt ℝ ∞ f u) :
    ∀ᶠ C : ℝ in atTop, (∀ u ∈ K, ‖f u‖ ≤ C) ∧ (∀ u ∈ K, ‖fderiv ℝ f u‖ ≤ C) ∧
      (∀ u ∈ K, ∀ v ∈ K, ‖f u - f v‖ ≤ C * ‖u-v‖) := by
  have h₁ (u : State) (hu : u ∈ K) := h u (ho hu)
  have hc : ContinuousOn f K := fun u hu => (h₁ u hu).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fderiv ℝ f) K := fun u hu =>
    ((h₁ u hu).fderiv_right (m := ∞) (by simp)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hc
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn hd
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop D] with C hm hd'
  have hf (u) (hu : u ∈ K) := (hD u hu).trans hd'
  exact ⟨fun u hu => (hM u hu).trans hm,hf,fun u hu v hnv =>
    hv.norm_image_sub_le_of_norm_fderiv_le
      (fun x hx => (h₁ x hx).differentiableAt (by simp)) hf hnv hu⟩

theorem speed_cost (hk : IsCompact K) (hv : Convex ℝ K) (ho : K ⊆ oblique) :
    ∃ C > (0:ℝ), ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ C * ‖u-v‖ := by
  have he : ∀ᶠ C : ℝ in atTop, ∀ i, ∀ u ∈ K, ∀ v ∈ K,
      |eigenvalue i u - eigenvalue i v| ≤ C * ‖u-v‖ := by
    apply eventually_all.mpr
    intro i
    filter_upwards [smooth_cost hk hv ho (fun _ hu => eigenvalue_smooth i hu)] with C hc
    intro u hu v hv'
    rw [← Real.norm_eq_abs]
    exact hc.2.2 u hu v hv'
  exact ((eventually_gt_atTop (0:ℝ)).and he).exists

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.convex_tube
#print axioms MHDFourCusp.MHD.General.speed_cost
