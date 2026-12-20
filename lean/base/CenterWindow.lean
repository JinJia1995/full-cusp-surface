import SideGap
import PlaneCorridor

/-!
# A fixed interval around the compression point

The two inner walls bound the tracks of the side labels by monotonicity.
We choose the radius first, then shorten the time interval so that the
distance traveled at speed ν is at most one third of this radius.
-/
namespace Cusp.SimpleWave.Reference
open Set Frame Normal

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

set_option maxHeartbeats 1000000 in
theorem center_window (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    (ν : ℝ) (hν : 0 ≤ ν) :
    let T := Plane.T w x₀
    let p := ref.track T 0
    ∃ d σ : ℝ, 0 < d ∧ 0 < σ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ σ →
      ∀ s ∈ Icc (T-τ) (T+τ),
        (ref.corridor.left s ≤ p-3*d ∧ p+3*d ≤ ref.corridor.right s) ∧
        ν*(s-(T-τ)) ≤ d ∧
        ∀ u ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)) ∪ Icc (ref.r/4) (3*ref.r/2),
          3*d ≤ |ref.track s u - p| := by
  intro T p
  obtain ⟨D,hD,gap⟩ := ref.side_gap wave
  obtain ⟨δ,hδ,separate⟩ := gap 0 le_rfl
  obtain ⟨ρ,hρ,_,corridor_time⟩ := ref.corridor_time wave
  let d := D/2
  have hd : 0 < d := half_pos hD
  have rate : 0 < 2*(1+ν) := by positivity
  refine ⟨d,min (min δ ρ) (d/(2*(1+ν))),hd,lt_min (lt_min hδ hρ) (div_pos hd rate),?_⟩
  intro τ hτ short s hs
  obtain ⟨near,small⟩ := le_min_iff.mp short
  obtain ⟨time,order⟩ := le_min_iff.mp near
  have outside (x : ℝ) (hx : x ≤ ref.corridor.left s ∨ ref.corridor.right s ≤ x) :
      3*d < |x-p| := by
    have dist := separate τ hτ time s hs x hx
    rw [zero_mul,add_zero] at dist
    exact lt_of_lt_of_le (show 3*d < 2*D by unfold d; linarith only [hD]) dist
  have left : ref.corridor.left s ≤ p-3*d := by
    by_contra! h
    have dist := outside _ (Or.inl h.le)
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (by positivity)] at dist
    exact lt_irrefl _ dist
  have right : p+3*d ≤ ref.corridor.right s := by
    by_contra! h
    have dist := outside _ (Or.inr h.le)
    rw [add_sub_cancel_left,abs_of_pos (by positivity)] at dist
    exact lt_irrefl _ dist
  refine ⟨⟨left,right⟩,?_,?_⟩
  · have length : s-(T-τ) ≤ 2*τ := by linarith only [hs.2]
    have bound := (le_div_iff₀ rate).mp small
    exact (mul_le_mul_of_nonneg_left length hν).trans (by linarith only [bound,hτ])
  obtain ⟨_,dl,dr⟩ := (corridor_time τ hτ order).2 s hs
  have mono {a b : ℝ} (slope : ∀ u ∈ Icc a b, 0 < deriv (ref.track s) u) :
      MonotoneOn (ref.track s) (Icc a b) := by
    have cont : Continuous (ref.track s) :=
      continuous_iff_continuousAt.mpr fun u => (ref.track_deriv wave s u).continuousAt
    exact (strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
      (fun u hu => slope u (interior_subset hu))).monotoneOn
  intro u hu
  apply (outside _ _).le
  rcases hu with hu | hu
  · exact Or.inl (mono dl hu (right_mem_Icc.mpr (hu.1.trans hu.2)) hu.2)
  · exact Or.inr (mono dr (left_mem_Icc.mpr (hu.1.trans hu.2)) hu hu.1)

end Cusp.SimpleWave.Reference
