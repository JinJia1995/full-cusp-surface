import MHDFourCusp.FirstSeparation
import MHDFourCusp.TiltedRestart27State

/-!
# Cartesian regularity away from the same physical contact

A positive lower bound on time gap plus longitudinal distance from
contact suffices. In particular there is no time-gap hypothesis shared
by the whole torus. Keep the amplitude-sized state bound for restart.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem Ball)
open Collar (fixedEigen)
open scoped ContDiff

theorem Budget.words_off_contact (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {c₀ : ℝ} (ball : Ball c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ δ > (0:ℝ), ∃ H ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      Source u q₀ t₀ ε c k A a b → q₀.e = (fixedEigen i).scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z t x, t₀ < t → t < t₀+T z → δ ≤ (t₀+T z-t)+|x-label (Y z)| →
      |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      let p := event t x z
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧ ‖u.sol p-MHD.rest‖ ≤ (1+M)*ε ∧
        ∀ α : Word, α.length ≤ 12 → ‖jet α u.sol p‖ ≤ H := by
  obtain ⟨B,hB,jetBound⟩ := w.unwound i
  have room : ∀ᶠ ε in 𝓝 (0:ℝ), (1+M)*ε < c₀ :=
    (show ContinuousAt (fun e : ℝ => (1+M)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using ball.pos)
  filter_upwards [jetBound,w.physical_separation i hk M,w.live_range i M,w.core_root i hk M,Ioo_mem_nhdsGT zero_lt_one,
    room.filter_mono nhdsWithin_le_nhds] with ε unclock sep range root he small
  intro δ hδ
  obtain ⟨η,fee,det⟩ := sep δ hδ
  obtain ⟨H,hH,words⟩ := Ordinary.uniform_cartesian 12 fee hB
    (isCompact_closedBall MHD.rest c₀) (fun _ hp => (ball.safe _ hp).1)
  refine ⟨H,hH,?_⟩
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up src row init z t x ht gap off hx p
  let s := t-t₀
  let d := h.trial z
  have hs : s ∈ Ico 0 d.T := by
    refine ⟨(sub_pos.mpr ht).le,?_⟩
    change t-t₀ < (h.trial z).T
    rw [h.trial_time z]
    linarith only [gap]
  have duration : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have short : s ≤ 4 := by linarith only [duration,hs.2,pow_le_one₀ he.1.le he.2.le (n := 50)]
  obtain ⟨v,hv,eq,_,_⟩ := root h hr left right src row init z s hs x hx
  have mem : v ∈ Icc (a 0) (b 0) := by rw [left,right]; exact hv
  let y : Icc a b := ⟨_,normalLabel_mem (h.center z) mem⟩
  let Z := d.F (atLabel s y)
  have J : η ≤ d.q.J Z := by
    apply det h hr left right src row init z s hs v hv
    rw [eq,h.trial_time,show T z-s=t₀+T z-t by dsimp [s]; ring]
    exact off
  have safe : d.q.U Z ∈ Metric.closedBall MHD.rest c₀ :=
    Metric.mem_closedBall.mpr ((range h src init z s hs y).trans small.le)
  have pay := unclock d h.positive h.small (h.supports.size z) hr left right lo up
    y (h.normal_phase z mem).2 s hs short
  have bound := words (d.data s hs y).1 J safe pay
  have data := h.normal_read started z mem hs
  have stamp : t₀+s=t := by unfold s; ring
  dsimp only at data
  rw [stamp,eq] at data
  obtain ⟨inside,smooth,same⟩ := data
  refine ⟨inside,smooth,?_,?_⟩
  · have val : u.sol p = d.q.U Z := same []
    rw [val]
    rw [← dist_eq_norm]
    exact range h src init z s hs y
  intro α hα
  change ‖jet α u.sol (event t x z)‖ ≤ H
  rw [same]
  exact bound α hα

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.words_off_contact
