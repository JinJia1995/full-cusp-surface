import PlaneCorridor
import PlaneCut

/-!
# Room for the entrance and the two side charts

The reference positions are strictly ordered on each of the three
label intervals used below. At the entrance this holds on the entire
interval. At later times we use the two sides separately. Taking the
minimum of the endpoint gaps in time gives one admissible error in
physical position.
-/
namespace Cusp.SimpleWave.Reference
open Set Frame Normal

variable {ι : Type} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

/-- The two endpoint gaps suffice for all labels in the smaller interval. -/
theorem track_clearance (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    {s₀ s₁ L l u R : ℝ} (time : s₀ ≤ s₁) (left : L < l) (middle : l ≤ u) (right : u < R)
    (slope : ∀ s ∈ Icc s₀ s₁, ∀ a ∈ Icc L R, 0 < deriv (ref.track s) a) :
    ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Icc s₀ s₁, ∀ a ∈ Icc l u, ∀ p : ℝ,
      |p-ref.track s a| ≤ η → p ∈ Icc (ref.track s L) (ref.track s R) := by
  have mono (s : ℝ) (hs : s ∈ Icc s₀ s₁) : StrictMonoOn (ref.track s) (Icc L R) := by
    have cont : Continuous (ref.track s) :=
      continuous_iff_continuousAt.mpr fun a => (ref.track_deriv wave s a).continuousAt
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) cont.continuousOn
    exact fun a ha => slope s hs a (interior_subset ha)
  have within : Icc l u ⊆ Icc L R := Icc_subset_Icc left.le right.le
  have small := within (left_mem_Icc.mpr middle)
  have large := within (right_mem_Icc.mpr middle)
  have wide := left.le.trans (middle.trans right.le)
  let gap := fun s => min (ref.track s l - ref.track s L) (ref.track s R - ref.track s u)
  have cont (a : ℝ) : Continuous (fun s => ref.track s a) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have continuous_gap : Continuous gap := ((cont l).sub (cont L)).min ((cont R).sub (cont u))
  obtain ⟨t,ht,least⟩ := isCompact_Icc.exists_isMinOn
    ⟨s₀,left_mem_Icc.mpr time⟩ continuous_gap.continuousOn
  have positive : 0 < gap t := lt_min
    (sub_pos.mpr (mono t ht (left_mem_Icc.mpr wide) small left))
    (sub_pos.mpr (mono t ht large (right_mem_Icc.mpr wide) right))
  refine ⟨gap t,positive,?_⟩
  intro s hs a ha p hp
  have lower := (mono s hs).monotoneOn small (within ha) ha.1
  have upper := (mono s hs).monotoneOn (within ha) large ha.2
  have h : |p-ref.track s a| ≤ gap s := hp.trans (least hs)
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp h
  exact ⟨by linarith only [lower,(abs_le.mp h₁).1],
    by linarith only [upper,(abs_le.mp h₂).2]⟩

set_option maxHeartbeats 1000000 in
theorem clearance (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    {τ : ℝ} (hτ : 0 < τ)
    (start : ∀ a ∈ Icc (-(3*ref.r/2)) (3*ref.r/2),
      0 < deriv (ref.track (Plane.T w x₀-τ)) a)
    (order : ∀ s ∈ Icc (Plane.T w x₀-τ) (Plane.T w x₀+τ),
      ref.corridor.left s ≤ ref.corridor.right s ∧
        (∀ a ∈ Icc (-(3*ref.r/2)) (-(ref.r/4)), 0 < deriv (ref.track s) a) ∧
        (∀ a ∈ Icc (ref.r/4) (3*ref.r/2), 0 < deriv (ref.track s) a)) :
    let T := Plane.T w x₀
    ∃ η : ℝ, 0 < η ∧
      (∀ a ∈ Icc (-ref.r) ref.r, ∀ p : ℝ, |p-ref.track (T-τ) a| ≤ η →
        p ∈ Icc (ref.corridor.m (T-τ)) (ref.corridor.M (T-τ))) ∧
      ∀ s ∈ Icc (T-τ) (T+τ),
        (∀ a ∈ Icc (-ref.r) (-(ref.r/2)), ∀ p : ℝ, |p-ref.track s a| ≤ η →
          p ∈ Icc (ref.corridor.m s) (ref.corridor.left s)) ∧
        (∀ a ∈ Icc (ref.r/2) ref.r, ∀ p : ℝ, |p-ref.track s a| ≤ η →
          p ∈ Icc (ref.corridor.right s) (ref.corridor.M s)) := by
  intro T
  have time : T-τ ≤ T+τ := by linarith only [hτ]
  have lo : -(3*ref.r/2) < -ref.r := by linarith only [ref.width]
  have hi : ref.r < 3*ref.r/2 := by linarith only [ref.width]
  obtain ⟨δ,hδ,initial⟩ := ref.track_clearance wave (le_refl (T-τ)) lo
    (show -ref.r ≤ ref.r by linarith only [ref.width]) hi (by
      intro s hs
      rw [le_antisymm hs.2 hs.1]
      exact start)
  obtain ⟨α,hα,left⟩ := ref.track_clearance wave time lo
    (show -ref.r ≤ -(ref.r/2) by linarith only [ref.width])
    (show -(ref.r/2) < -(ref.r/4) by linarith only [ref.width])
    (fun s hs => (order s hs).2.1)
  obtain ⟨β,hβ,right⟩ := ref.track_clearance wave time
    (show ref.r/4 < ref.r/2 by linarith only [ref.width])
    (show ref.r/2 ≤ ref.r by linarith only [ref.width]) hi
    (fun s hs => (order s hs).2.2)
  refine ⟨min δ (min α β),lt_min hδ (lt_min hα hβ),?_,?_⟩
  · intro a ha p hp
    exact initial (T-τ) ⟨le_rfl,le_rfl⟩ a ha p (hp.trans (min_le_left _ _))
  intro s hs
  constructor
  · intro a ha p hp
    exact left s hs a ha p (hp.trans ((min_le_right _ _).trans (min_le_left _ _)))
  · intro a ha p hp
    exact right s hs a ha p (hp.trans ((min_le_right _ _).trans (min_le_right _ _)))

end Cusp.SimpleWave.Reference
