import MHDFourCusp.TiltedContactMotion
import MHDFourCusp.TiltedMovingCommon

/-!
# Independence of the transverse lift at contact

Two prescribed lifts may select different tilted trials. On their
shared physical line both clocks run at speed one. Equality of their
position germs propagates along that line, and the positive quadratic
lower bound gives uniqueness of the limiting pressure label.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart D db dy label)
open History (speed)

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart}
  {a b : Strip.Point 2} {i : Family} {t₀ ε κ k : ℝ} {w : Budget}
  {T : Angles → ℝ} {Y : Angles → Point}

namespace CenteredPencil
variable (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)

private theorem same_ray {z v : Angles} {y : Icc a b} {s : ℝ}
    (hz : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    (hv : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset v y j)
    (hs : s ∈ Ico 0 (T z)) (height : T z = T v) :
    (h.trial z).q.Φ =ᶠ[𝓝 (atLabel (t₀+s) y)] (h.trial v).q.Φ := by
  let p := fun r => atLabel (t₀+r) y
  have hp : Continuous p :=
    ((continuous_const.add continuous_id).smul continuous_const).add continuous_const
  have onLine (θ) (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset θ y j)
      (stamp : T z = T θ) (r) (hr : r ∈ Icc 0 s) :
      Smooth (h.trial θ).q (p r) ∧
      (h.trial θ).q.u =ᶠ[𝓝 ((h.trial θ).q.graph (p r))] u.sol := by
    have live : r ∈ Ico 0 (h.trial θ).T := by
      rw [h.trial_time,← stamp]
      exact ⟨hr.1,hr.2.trans_lt hs.2⟩
    have field := (h.trial θ).data r live y
    dsimp only at field
    rw [(h.trial θ).clock,center_speed phase y (fun _ => rfl),mul_one] at field
    exact ⟨field.1,field.2.2.2.2.2⟩
  refine chart_overlap_germ (p := p) hs.1 hp (by rw [(h.trial z).row,(h.trial v).row])
    (by simp only [p,add_zero,(h.trial z).initial,(h.trial v).initial])
    (fun r hr => (onLine z hz rfl r hr).1) (fun r hr => (onLine v hv height r hr).1) ?_
  intro r hr meet
  exact (onLine z hz rfl r hr).2.trans (by rw [meet]; exact (onLine v hv height r hr).2.symm)

private theorem read_period {E : Type*} {y : Icc a b} {z : Angles}
    (f : Point → E) (per : ∀ j, Function.Periodic f ((2*Real.pi) • dy j))
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) (s : ℝ) :
    f (atLabel s y) = f (FullAtlas.event s (y.val 0) z) := by
  have eq : atLabel s y = FullAtlas.event s (y.val 0) (fun j => y.val j.succ) :=
    Terminal.ClockVariation.space_event s y
  have tr : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = atLabel s y (some j.succ)-z j := by
    change ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = FullAtlas.transverse (atLabel s y) j-z j
    rw [eq,FullAtlas.transverse_event]
    exact phase
  have r := angle_transfer f per tr
  rw [eq,FullAtlas.time_event,FullAtlas.long_event] at r
  rwa [eq]

/-- At any representative of z the selected trial has the same
physical values and spacings along the entire unit-speed ray. -/
theorem compare_lifts {z v : Angles} {y : Icc a b}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z (h.center v) j)
    (hz : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j)
    (same : y.val 0 = (h.center v).val 0)
    (height : T z = T v) {s : ℝ} (hs : s ∈ Ico 0 (T z)) :
    let d := h.trial z
    let e := h.trial v
    d.q.Φ (d.F (atLabel s y)) = e.q.Φ (e.F (atLabel s (h.center v))) ∧
    d.q.J (d.F (atLabel s y)) = e.q.J (e.F (atLabel s (h.center v))) := by
  have germ := h.same_ray phase (h.phase v) hs height
  have per (f : Point → ℝ) (hf : ∀ j, Function.Periodic f ((2*Real.pi) • dy j)) :
      f (atLabel (t₀+s) y) = f (atLabel (t₀+s) (h.center v)) := by
    rw [read_period f hf hz,read_period f hf phase,same]
  dsimp only
  rw [(h.trial z).clock,(h.trial v).clock,center_speed hz y (fun _ => rfl),
    center_speed (h.phase v) (h.center v) (fun _ => rfl),mul_one]
  constructor
  · exact (per (h.trial z).q.Φ (h.periodic z)).trans germ.self_of_nhds
  · have jj := per (h.trial z).q.J (fun j => spacing_periodic (h.trial z).q (h.periodic z j))
    exact jj.trans (congrArg (fun L : Point →L[ℝ] ℝ => L db) (germ.fderiv_eq (𝕜 := ℝ)))

end CenteredPencil

theorem Budget.match_lifts (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k A a b →
      ∀ z v, T z = T v →
      (∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z (h.center v) j) →
      (h.center z).val 0 = (h.center v).val 0 ∧ label (Y z) = label (Y v) := by
  filter_upwards [self_mem_nhdsWithin,w.normal_slices i hk] with ε he slices
  change 0 < ε at he
  intro P u q₀ a b t₀ κ r c A T Y h hr left right src z v height phase
  let d := h.trial z
  let e := h.trial v
  let l := (h.center v).val 0
  have mem : l ∈ Icc (a 0) (b 0) := ⟨(h.center v).property.1 0,(h.center v).property.2 0⟩
  let y : Icc a b := ⟨_,normalLabel_mem (h.center z) mem⟩
  have old : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j := by
    simpa only [offset,y,normalLabel_succ] using h.phase z
  have same : y.val 0 = (h.center v).val 0 := normalLabel_zero (h.center z) l
  have positive : 0 < T z := (h.duration z).1
  have slice := (slices d hr left right src (h.trial_last z) (h.center z) (h.zero z)).1
  have lim := (h.trial_last v).limit.tendsto_at (h.center v)
  rw [h.trial_time v,← height,h.zero v] at lim
  have low : tubeLow i k * (l - (h.center z).val 0)^2 ≤ 0 := by
    apply ge_of_tendsto lim
    filter_upwards [Ico_mem_nhdsLT positive] with s hs
    have live : s ∈ Ico 0 d.T := by rw [show d.T = T z from h.trial_time z]; exact hs
    have bound := ((slice s live).bounds l (by unfold Tube.Labels; rwa [← left,← right])).1
    refine le_trans ?_ (bound.trans_eq (h.compare_lifts phase old same height hs).2)
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (mul_pos he (sub_pos.mpr live.2)).le) (tubeLow_pos i hk).le
  have lab : (h.center z).val 0 = (h.center v).val 0 := by
    by_contra hn
    exact not_le.mpr (mul_pos (tubeLow_pos i hk) (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hn)))) low
  have a₁ := h.position_limit z
  have a₂ := h.position_limit v
  dsimp only at a₁ a₂
  rw [h.trial_time] at a₁
  rw [h.trial_time,← height] at a₂
  refine ⟨lab,tendsto_nhds_unique_of_eventuallyEq a₁ a₂ ?_⟩
  filter_upwards [Ico_mem_nhdsLT positive] with s hs
  exact (h.compare_lifts phase (h.phase z) lab height hs).1

/-- The selected times can be periodic even when the choices of tilts
and trial representatives are not. The longitudinal label and position
are nevertheless periodic. -/
theorem Budget.periodic_coordinates (w : Budget) (i : Family) (hk : 0 < k) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r → Source u q₀ t₀ ε c k A a b →
      (∀ j z, T (Terminal.turn j z) = T z) →
      ∀ j z, (h.center (Terminal.turn j z)).val 0 = (h.center z).val 0 ∧
        label (Y (Terminal.turn j z)) = label (Y z) := by
  filter_upwards [w.match_lifts i hk] with ε unique
  intro P u q₀ a b t₀ κ r c A T Y h hr left right src per j z
  apply unique h hr left right src _ _ (per j z)
  intro m
  obtain ⟨n,hn⟩ := h.phase z m
  by_cases eq : m = j
  · refine ⟨n-1,?_⟩
    simp only [offset,Terminal.turn,Pi.add_apply,Pi.smul_apply,eq,Pi.single_eq_same,
      smul_eq_mul,mul_one,Int.cast_sub,Int.cast_one] at hn ⊢
    linarith only [hn]
  · exact ⟨n,by simpa [offset,Terminal.turn,Pi.single_apply,eq] using hn⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.match_lifts
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.periodic_coordinates
