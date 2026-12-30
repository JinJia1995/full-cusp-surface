import MHDFourCusp.GeneralPencilState
import MHDFourCusp.GeneralPencilRoots
import MHDFourCusp.TiltedRestart27CoreWords

/-!
# Uniform Cartesian derivatives in the physical core
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureRows (Chart label)
open CartesianEnergy (perturbedProblem)
open scoped ContDiff

theorem Budget.core_words_at (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {c₀ R₀ H₀ : ℝ} (pos : 0 < c₀) (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ δ > (0:ℝ), ∀ V₀ : State, Metric.closedBall V₀ c₀ ⊆ Ω →
    ∃ H ≥ (0:ℝ), ∀ {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ r c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (_h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → 0 < r → a 0 = -r → b 0 = r →
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      ∀ {e₀ : PressureRows.Eigen} {U₀ : State}, BranchBounds e₀ U₀ R₀ H₀ →
      Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ R₀/2) →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (V₀,0) ≤ M*ε) →
      ∀ z t x, t₀ < t → t+δ < t₀+T z → |x-label (Y z)| < coreWidth i k w.Δ*ε^6 →
      let p := event t x z
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧ u.sol p ∈ Metric.closedBall V₀ c₀ ∧
        ∀ α : Word, α.length ≤ 12 → ‖jet α u.sol p‖ ≤ H := by
  obtain ⟨B,hB,jetBound⟩ := w.unwound i
  have room : ∀ᶠ ε in 𝓝 (0:ℝ), (1+M)*ε < c₀ :=
    (show ContinuousAt (fun e : ℝ => (1+M)*e) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using pos)
  filter_upwards [jetBound,w.live_range_at i M,w.core_root_at i hk hR₀ hH₀,Ioo_mem_nhdsGT zero_lt_one,
    room.filter_mono nhdsWithin_le_nhds] with ε unclock range root he small
  intro δ hδ V₀ live
  have fee := mul_pos (tubeLow_pos i hk) (mul_pos he.1 hδ)
  obtain ⟨H,hH,words⟩ := Ordinary.uniform_cartesian 12 fee hB
    (isCompact_closedBall V₀ c₀) live
  refine ⟨H,hH,?_⟩
  intro ξ u q₀ a b t₀ κ r c A T Y h started hr left right lo up e₀ U₀ branch src row inside₀ init z t x ht gap hx p
  let s := t-t₀
  let d := h.trial z
  have free : δ < d.T-s := by
    change δ < (h.trial z).T-(t-t₀)
    rw [h.trial_time z]
    linarith only [gap]
  have hs : s ∈ Ico 0 d.T := ⟨(sub_pos.mpr ht).le,by linarith only [hδ,free]⟩
  have duration : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have short : s ≤ 4 := by linarith only [duration,hs.2,pow_le_one₀ he.1.le he.2.le (n := 50)]
  obtain ⟨v,hv,eq,lower,_⟩ := root h hr left right branch src row inside₀ z s hs x hx
  have mem : v ∈ Icc (a 0) (b 0) := by rw [left,right]; exact hv
  let y : Icc a b := ⟨_,normalLabel_mem (h.center z) mem⟩
  let Z := d.F (atLabel s y)
  have J : tubeLow i k*(ε*δ) ≤ d.q.J Z :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left free.le he.1.le)
      (tubeLow_pos i hk).le).trans lower
  have safe : d.q.U Z ∈ Metric.closedBall V₀ c₀ :=
    Metric.mem_closedBall.mpr ((range h (V₀ := V₀) src init z s hs y).trans small.le)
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
    exact safe
  intro α hα
  change ‖jet α u.sol (event t x z)‖ ≤ H
  rw [same]
  exact bound α hα

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_words_at
