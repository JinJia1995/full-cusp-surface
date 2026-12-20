import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod

open Set Filter Asymptotics
open scoped Topology
namespace Cusp.LocalConstruction
noncomputable section

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def timeSpaceCLM (a : E) (B : X →L[ℝ] E) : (ℝ × X) →L[ℝ] E :=
  ((ContinuousLinearMap.fst ℝ ℝ X).smulRight a) + B.comp (ContinuousLinearMap.snd ℝ ℝ X)

@[simp] theorem timeSpaceCLM_apply (a : E) (B : X →L[ℝ] E) (v : ℝ × X) :
    timeSpaceCLM a B v = v.1 • a + B v.2 := rfl

/-- Combine spatial differentiability at the fixed center time with a
jointly continuous time derivative on the surrounding open strip. -/
theorem hasFDerivAt_of_time_space (s : Set ℝ) (hs : IsOpen s)
    (g : ℝ × X → E) (a : ℝ × X → E) (B : X →L[ℝ] E)
    (z : ℝ × X) (hz : z.1 ∈ s)
    (ht : ∀ t ∈ s, ∀ x, HasDerivAt (fun q => g (q,x)) (a (t,x)) t)
    (ha : ContinuousAt a z)
    (hx : HasFDerivAt (fun x => g (z.1,x)) B z.2) :
    HasFDerivAt g (timeSpaceCLM (a z) B) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]
  intro ε hε
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hs.mem_nhds hz)
  obtain ⟨d,hd,hD⟩ := Metric.continuousAt_iff.mp ha (ε/2) (by positivity)
  have hS := isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hx) (show 0 < ε/2 by positivity)
  have hSnd : Tendsto (Prod.snd : ℝ × X → X) (𝓝 0) (𝓝 0) := by
    simpa only [Prod.snd_zero] using (continuous_snd.continuousAt (x := (0 : ℝ × X))).tendsto
  have hS' := hSnd.eventually (by simpa using hS :
    ∀ᶠ y in 𝓝 (0 : X), ‖g (z.1,z.2+y)-g z-B y‖ ≤ (ε/2)*‖y‖)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ × X) (lt_min hr hd),hS'] with h hh hspace
  rw [Metric.mem_ball,dist_zero_right,lt_min_iff] at hh
  let y := z.2+h.2
  let J := Metric.ball z.1 (min r d)
  let F := fun t => g (t,y) - (t-z.1) • a z
  have hJ : J ⊆ s := (Metric.ball_subset_ball (min_le_left _ _)).trans hR
  have h₁ : z.1 ∈ J := Metric.mem_ball_self (lt_min hr hd)
  have h₂ : z.1+h.1 ∈ J := by
    rw [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left]
    exact lt_min (lt_of_le_of_lt (norm_fst_le h) hh.1) (lt_of_le_of_lt (norm_fst_le h) hh.2)
  have hbd (t : ℝ) (ht' : t ∈ J) : ‖a (t,y)-a z‖ ≤ ε/2 := by
    rw [Metric.mem_ball,lt_min_iff] at ht'
    have hprod : dist (t,y) z < d := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨ht'.2,?_⟩
      rw [dist_eq_norm,show y-z.2=h.2 by simp [y]]
      exact (norm_snd_le h).trans_lt hh.2
    exact (by simpa only [dist_eq_norm] using hD hprod : ‖a (t,y)-a z‖ < ε/2).le
  have hdif (t : ℝ) (ht' : t ∈ J) : HasDerivAt F (a (t,y)-a z) t := by
    simpa only [F,one_smul] using (ht t (hJ ht') y).sub
      (((hasDerivAt_id' t).sub_const z.1).smul_const (a z))
  have he := (convex_ball (z.1) (min r d)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht' => (hdif t ht').hasDerivWithinAt) hbd h₁ h₂
  have htime : ‖g (z.1+h.1,y)-g (z.1,y)-h.1 • a z‖ ≤ (ε/2)*‖h.1‖ := by
    convert he using 1
    · simp only [F,add_sub_cancel_left,sub_self,zero_smul,sub_zero]; abel
    · rw [add_sub_cancel_left]
  simp only [Prod.mk_add_mk,timeSpaceCLM_apply]
  change ‖g (z.1+h.1,y)-g z-(h.1 • a z+B h.2)‖ ≤ ε*‖h‖
  rw [show g (z.1+h.1,y)-g z-(h.1 • a z+B h.2) =
    (g (z.1+h.1,y)-g (z.1,y)-h.1 • a z)+(g (z.1,y)-g z-B h.2) by abel]
  have hsp : ‖g (z.1,y)-g z-B h.2‖ ≤ (ε/2)*‖h.2‖ := hspace
  refine (norm_add_le _ _).trans ((add_le_add htime hsp).trans ?_)
  have h₁' := mul_le_mul_of_nonneg_left (norm_fst_le h) (by positivity : 0 ≤ ε/2)
  have h₂' := mul_le_mul_of_nonneg_left (norm_snd_le h) (by positivity : 0 ≤ ε/2)
  linarith only [h₁',h₂']

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.hasFDerivAt_of_time_space
