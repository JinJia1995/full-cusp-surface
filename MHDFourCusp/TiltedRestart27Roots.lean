import MHDFourCusp.TiltedRestart27Anchor
import MHDFourCusp.TiltedRestart27Angular

/-!
# Actual inverse images throughout the open contact cylinder
-/
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart D db label)
open Divergence (dt)
open CartesianEnergy (perturbedProblem)
open Collar (fixedEigen)
open History (speed)
open scoped ContDiff

theorem Budget.core_root (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < r → a 0 = -r → b 0 = r →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z, let d := h.trial z
      let y := h.center z
      ∀ s ∈ Ico 0 d.T, ∀ x, |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      ∃ v ∈ Tube.Labels r, normalPosition d.q d.F y s v = x ∧
        tubeLow i k*(ε*(d.T-s)) ≤ normalSpacing d.q d.F y s v ∧
        tubeLow i k/3*|v-y.val 0|^3 ≤ |x-d.q.Φ (d.F (atLabel s y))| := by
  filter_upwards [w.normal_slices i hk,w.core_motion i hk M,self_mem_nhdsWithin] with ε slice move he
  intro P u q₀ a b t₀ κ r c A T Y h hr left right src row init z d y s hs x hx
  change 0 < ε at he
  have J := (slice d hr left right src (h.trial_last z) y (h.zero z)).1 s hs
  have dx (v) (hv : v ∈ Tube.Labels r) :
      HasDerivAt (normalPosition d.q d.F y s) (normalSpacing d.q d.F y s v) v :=
    d.normalPosition_deriv y hs (by rw [left,right]; exact hv)
  have support : normalPosition d.q d.F y s (y.val 0) = d.q.Φ (d.F (atLabel s y)) := by
    rw [normalPosition,normalLabel_self]
  have hz := move h src row init z s hs
  have near : |x-normalPosition d.q d.F y s (y.val 0)| < tubeLow i k/3*(r/2)^3 := by
    rw [support]
    refine lt_of_lt_of_le ?_ (coreWidth_scale hk w.hΔ (d.right.trans_eq right))
    have add := abs_sub_le x (label (Y z)) (d.q.Φ (d.F (atLabel s y)))
    rw [abs_sub_comm (label (Y z))] at add
    linarith only [hx,hz,add]
  have root := J.root_support (mul_pos he (sub_pos.mpr hs.2)) dx near
  rwa [support] at root

variable {ε t₀ κ s x : ℝ} {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {a b : Strip.Point 2} {q₀ : Chart} {i : Family} {w : Budget}
  {z : Angles} {T : Angles → ℝ} {Y : Angles → Point}

theorem CenteredPencil.normal_phase (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (z : Angles) {v : ℝ} (hv : v ∈ Icc (a 0) (b 0)) :
    let y : Icc a b := ⟨_,normalLabel_mem (h.center z) hv⟩
    (∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = offset z y j) ∧
      speed κ (h.p z) (offset z y) = 1 := by
  intro y
  have eq (j : Fin 2) : y.val j.succ = (h.center z).val j.succ :=
    normalLabel_succ (h.center z) v j
  refine ⟨?_,center_speed (h.phase z) y eq⟩
  intro j
  change ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = y.val j.succ-z j
  rw [eq]
  exact h.phase z j

theorem CenteredPencil.normal_read (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y)
    (started : 0 < t₀) (z : Angles) {v : ℝ} (hv : v ∈ Icc (a 0) (b 0))
    (hs : s ∈ Ico 0 (h.trial z).T) :
    let d := h.trial z
    let y := h.center z
    let p := event (t₀+s) (normalPosition d.q d.F y s v) z
    p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
      ∀ α : Word, jet α u.sol p = jet α d.q.u (physicalRay d.q d.F (normalLabel y v) s) := by
  intro d y p
  let a' : Icc a b := ⟨_,normalLabel_mem y hv⟩
  let q := d.q.graph (d.F (atLabel s a'))
  have data := d.data s hs a'
  obtain ⟨ph,unit⟩ := h.normal_phase z hv
  have stamp : q = event (t₀+s) (normalPosition d.q d.F y s v) (fun j => a'.val j.succ) := by
    have clock : d.F (atLabel s a') = atLabel (t₀+s) a' := by
      rw [d.clock,unit,mul_one]
    change d.q.graph (d.F (atLabel s a')) =
      event (t₀+s) (d.q.Φ (d.F (atLabel s a'))) _
    rw [clock]
    have e : atLabel (t₀+s) a' = event (t₀+s) (a'.val 0) (fun j => a'.val j.succ) :=
      Terminal.ClockVariation.space_event _ _
    rw [e,Terminal.event_graph]
    rfl
  have phase (j : Fin 2) : ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = q (some j.succ)-z j := by
    change ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = FullAtlas.transverse q j-z j
    rw [stamp,FullAtlas.transverse_event]
    exact ph j
  have pos : 0 < Cartesian.time 2 q := by rw [stamp,FullAtlas.time_event]; exact add_pos_of_pos_of_nonneg started hs.1
  have e := angular_words (u := u) phase data.2.2.2.2.1 pos data.2.2.2.2.2 data.1.physical
  have time : Cartesian.time 2 q = t₀+s := by rw [stamp,FullAtlas.time_event]
  have axis : Cartesian.longitudinal 2 q = normalPosition d.q d.F y s v := by
    rw [stamp,FullAtlas.long_event]
  rw [time,axis] at e
  exact e

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_root
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.CenteredPencil.normal_read
