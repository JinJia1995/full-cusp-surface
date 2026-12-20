import FriedrichsRepoPairRate
import Mathlib.Topology.UniformSpace.UniformConvergence

namespace Cusp.LocalConstruction
open Set Filter
open scoped Topology
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [CompleteSpace Y]
variable {X : Type*}

/-- A uniform two-radius estimate gives a complete-space limit and
retains the one-radius error after sending the other radius to zero. -/
theorem uniform_limit_of_pair_radius_rate
    (U : ℕ → X → Y) (s : Set X) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0))
    {C : ℝ}
    (hpair : ∀ n m x, x ∈ s → ‖U n x-U m x‖ ≤ C*(a n+a m)) :
    ∃ limit : X → Y, (∀ n x, x ∈ s → ‖U n x-limit x‖ ≤ C*a n) ∧
      TendstoUniformlyOn U limit atTop s := by
  classical
  have hca : Tendsto (fun n => C*a n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul ha
  have hc (x : X) (hx : x ∈ s) : CauchySeq (fun n => U n x) := by
    refine Metric.cauchySeq_iff.mpr (fun ε hε => ?_)
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hca (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity)))
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm]
    refine (hpair n m x hx).trans_lt ?_
    have h₁ := hN n hn
    have h₂ := hN m hm
    change C*a n < ε/2 at h₁
    change C*a m < ε/2 at h₂
    rw [mul_add]
    linarith only [h₁,h₂]
  let V : X → Y := fun x => if hx : x ∈ s then Classical.choose (cauchySeq_tendsto_of_complete (hc x hx)) else 0
  have hv (x : X) (hx : x ∈ s) : Tendsto (fun n => U n x) atTop (𝓝 (V x)) := by
    simp only [V,dif_pos hx]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete (hc x hx))
  have hbound (n : ℕ) (x : X) (hx : x ∈ s) : ‖U n x - V x‖ ≤ C*a n := by
    have h := (tendsto_const_nhds (x := U n x)).sub (hv x hx)
    have h' : Tendsto (fun m => C*(a n+a m)) atTop (𝓝 (C*a n)) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := C)).mul ((tendsto_const_nhds (x := a n)).add ha)
    exact le_of_tendsto_of_tendsto h.norm h' (Eventually.of_forall fun m => hpair n m x hx)
  refine ⟨V,hbound,?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hca (gt_mem_nhds hε)] with n hn x hx
  rw [dist_eq_norm, norm_sub_rev]
  exact (hbound n x hx).trans_lt hn

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.uniform_limit_of_pair_radius_rate
