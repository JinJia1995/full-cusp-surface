import PlaneCorridor

/-!
# Separation of the side intervals from the compression point

At first compression the two inner trajectories lie on opposite
sides of the central trajectory. We reserve one quarter of the smaller
distance for the motion of the inner trajectories and another quarter
for propagation back to the entrance slice. The remaining distance
allows a cutoff near the center.
-/
namespace Cusp.SimpleWave.Reference
open Set Filter Frame Normal
open scoped Topology

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 1600000 in
theorem side_gap (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀) :
    ∃ d : ℝ, 0 < d ∧ ∀ ν : ℝ, 0 ≤ ν →
    ∃ σ : ℝ, 0 < σ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
      let T := Plane.T w x₀
      ∀ s ∈ Icc (T-τ) (T+τ), ∀ p : ℝ,
        (p ≤ ref.corridor.left s ∨ ref.corridor.right s ≤ p) →
        2*d + ν*(s-(T-τ)) ≤ |p-ref.track T 0| := by
  let T := Plane.T w x₀
  let x := ref.track T 0
  have hr : 0 < ref.r/4 := by linarith only [ref.width]
  have terminal (a : ℝ) (ha : |a| < 2*ref.r) (hne : a ≠ 0) :
      0 < deriv (ref.track T) a := by
    rw [(ref.track_deriv wave T a).deriv]
    exact (mul_pos ref.low (sq_pos_of_ne_zero hne)).trans_le (ref.quadratic a ha).1
  have cont : Continuous (ref.track T) :=
    continuous_iff_continuousAt.mpr fun a => (ref.track_deriv wave T a).continuousAt
  have left : StrictMonoOn (ref.track T) (Icc (-(ref.r/4)) 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    apply terminal a _ ha.2.ne
    rw [abs_lt]
    constructor <;> linarith only [ha.1,ha.2,ref.width]
  have right : StrictMonoOn (ref.track T) (Icc 0 (ref.r/4)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    rw [interior_Icc]
    intro a ha
    apply terminal a _ ha.1.ne'
    rw [abs_lt]
    constructor <;> linarith only [ha.1,ha.2,ref.width]
  have neg := neg_neg_of_pos hr
  have low : ref.corridor.left T < x :=
    left (left_mem_Icc.mpr neg.le) (right_mem_Icc.mpr neg.le) neg
  have high : x < ref.corridor.right T :=
    right (left_mem_Icc.mpr hr.le) (right_mem_Icc.mpr hr.le) hr
  let d := min (x-ref.corridor.left T) (ref.corridor.right T-x) / 4
  have hd : 0 < d := div_pos (lt_min (sub_pos.mpr low) (sub_pos.mpr high)) (by norm_num)
  have hl : ref.corridor.left T < x-3*d := by
    have h : d ≤ (x-ref.corridor.left T)/4 :=
      div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    linarith only [h,hd]
  have hu : x+3*d < ref.corridor.right T := by
    have h : d ≤ (ref.corridor.right T-x)/4 :=
      div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    linarith only [h,hd]
  have near : ∀ᶠ s in 𝓝 T, ref.corridor.left s < x-3*d ∧ x+3*d < ref.corridor.right s :=
    ((ref.corridor.cl.tendsto T).eventually (gt_mem_nhds hl)).and
      ((ref.corridor.cr.tendsto T).eventually (lt_mem_nhds hu))
  obtain ⟨δ,hδ,window⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp near
  refine ⟨d,hd,?_⟩
  intro ν hν
  have rate : 0 < 2*(1+ν) := by positivity
  refine ⟨min δ (d/(2*(1+ν))),lt_min hδ (div_pos hd rate),?_⟩
  intro τ hτ short
  have small : τ*(2*(1+ν)) ≤ d := (le_div_iff₀ rate).mp (short.trans (min_le_right _ _))
  intro _ s hs p hp
  have close : |s-T| ≤ τ := by
    rw [abs_le]
    constructor <;> linarith only [hs.1,hs.2]
  obtain ⟨hl',hu'⟩ := window (show s ∈ Metric.closedBall T δ by
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact close.trans (short.trans (min_le_left _ _)))
  have travel : ν*(s-(T-τ)) ≤ d := by
    have length : s-(T-τ) ≤ 2*τ := by linarith only [hs.2]
    exact (mul_le_mul_of_nonneg_left length hν).trans (by linarith only [small,hτ])
  change 2*d + ν*(s-(T-τ)) ≤ |p-x|
  rcases hp with hp | hp
  · linarith only [hp,hl',travel,neg_le_abs (p-x)]
  · linarith only [hp,hu',travel,le_abs_self (p-x)]

end Cusp.SimpleWave.Reference
