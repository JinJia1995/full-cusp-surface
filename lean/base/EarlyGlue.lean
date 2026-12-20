import EarlyCylinder
import ArcPropagation

/-!
# Joining two physical solutions at a restart

Both solutions exist on an open time interval about the restart.
Their Cauchy traces agree on the whole slice. Finite propagation
therefore gives equality on a neighborhood of every point of the
slice. The function obtained by switching solutions there is locally
one of the two smooth fields, including at the switching time.
-/
namespace Cusp.Reg
open Set Filter Normal SimpleWave Strip
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {pre : Region e t (Axes.origin e t) ax.L E k N L}
  {ν h ρ : ℝ} {f U V : D → E}

set_option maxHeartbeats 1600000 in
theorem Geometry.early_glue (geo : Geometry ax pre b A ν) (hh : h ∈ Icc 0 pre.stop)
    (hρ : 0 < ρ) (sol : Segment ax pre f h U)
    (restart : Tube ax pre (h-ρ) (h+ρ) V) (trace : ∀ x, θ x = h → V x = U x) :
    ∃ W, Segment ax pre f (min pre.stop (h+ρ/2)) W := by
  obtain ⟨ε,hε,old⟩ := sol.padded
  let δ := min ε (ρ/2)
  have hδ : 0 < δ := lt_min hε (half_pos hρ)
  have small : δ ≤ ε := min_le_left _ _
  have half : δ ≤ ρ/2 := min_le_right _ _
  have room : δ ≤ ρ := half.trans (half_le_self hρ.le)
  have left : Tube ax pre (h-δ) (h+δ) U :=
    old.restrict (Icc_subset_Icc (by linarith only [hh.1,small]) (add_le_add le_rfl small))
  have right : Tube ax pre (h-δ) (h+δ) V :=
    restart.restrict (Icc_subset_Icc (sub_le_sub_left room _) (add_le_add le_rfl room))
  have mid : h ∈ Ioo (h-δ) (h+δ) := ⟨sub_lt_self h hδ,lt_add_of_pos_right h hδ⟩
  have seam (x : D) (hx : θ x = h) : V =ᶠ[𝓝 x] U := by
    apply geo.outside right left mid (p := l x-1) (d := 0)
      (fun z hz _ => trace z hz) (by rwa [hx])
    simp [hx]
  let W := fun x => if θ x ≤ h then U x else V x
  have past (x : D) (hx : θ x ≤ h) : W =ᶠ[𝓝 x] U := by
    rcases hx.eq_or_lt with eq|lt
    · filter_upwards [seam x eq] with z hz
      simp only [W,hz,ite_self]
    · filter_upwards [(θ.continuous.tendsto x).eventually (gt_mem_nhds lt)] with z hz
      exact if_pos hz.le
  have future (x : D) (hx : h < θ x) : W =ᶠ[𝓝 x] V := by
    filter_upwards [(θ.continuous.tendsto x).eventually (lt_mem_nhds hx)] with z hz
    exact if_neg (not_le.mpr hz)
  refine ⟨W,⟨δ,hδ,⟨?_,?_,?_⟩⟩,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases le_or_gt (θ x) h with hx|hx
    · exact old.smooth.contDiffAt.congr_of_eventuallyEq (past x hx)
    · exact restart.smooth.contDiffAt.congr_of_eventuallyEq (future x hx)
  · intro i x
    simp only [W,map_add,(ax.common_period i).1,add_zero,old.per i x,restart.per i x]
  · intro x hx
    rcases le_or_gt (θ x) h with before|after
    · have ht : θ x ∈ Icc (-ε) (h+ε) :=
        ⟨(neg_le_neg small).trans hx.1,before.trans (le_add_of_nonneg_right hε.le)⟩
      exact (old.phys x ht).congr (past x before)
    · have last : min pre.stop (h+ρ/2) ≤ h+ρ/2 := min_le_right _ _
      have ht : θ x ∈ Icc (h-ρ) (h+ρ) :=
        ⟨(sub_le_self h hρ.le).trans after.le,by linarith only [last,hx.2,half]⟩
      exact (restart.phys x ht).congr (future x after)
  · intro x hx
    exact (past x (hx.trans_le hh.1)).eq_of_nhds.trans (sol.trace x hx)

end Cusp.Reg
