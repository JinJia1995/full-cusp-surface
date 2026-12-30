import MHDFourCusp.GeneralPencilMotion
import MHDFourCusp.TiltedRestart27Anchor

/-!
# Anchor Lipschitz bound on a variable spectral ball
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development Problem)
open FullCover (Angles)
open PressureRows (Chart D label)
open Divergence (dt)
open scoped ContDiff

theorem Budget.anchor_lipschitz_at (w : Budget) (i : Family) {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∃ C > (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      ∀ {e₀ : PressureRows.Eigen} {U₀ : State}, BranchBounds e₀ U₀ R₀ H₀ →
      Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ R₀/2) →
      ∀ z, let d := h.trial z
      let y := h.center z
      let X := fun t => d.q.Φ (d.F (atLabel t y))
      ∀ s ∈ Ico 0 d.T, |X s - label (Y z)| ≤ C*(d.T-s) ∧
        ∀ t ∈ Ico 0 d.T, |X s-X t| ≤ C*|s-t| := by
  obtain ⟨C,hC,rate⟩ := w.line_at i hR₀ hH₀
  refine ⟨C,hC,?_⟩
  filter_upwards [rate] with ε speed
  intro P u q₀ a b t₀ κ c k A T Y h e₀ U₀ branch src row init z d y X s hs
  have move (t : ℝ) (ht : t ∈ Ico 0 d.T) : |X s-X t| ≤ C*|s-t| :=
    d.anchor_lip (center_speed (h.phase z) y (fun _ => rfl))
      (speed d branch src row init (h.trial_last z) y (h.zero z)) hs ht
  refine ⟨?_,move⟩
  have ht : Tendsto (fun t => t) (𝓝[<] d.T) (𝓝 d.T) := nhdsWithin_le_nhds
  have hx : Tendsto X (𝓝[<] d.T) (𝓝 (label (Y z))) := h.position_limit z
  have e := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := X s)).sub hx).abs
    ((ht.const_sub s).abs.const_mul C) (eventually_of_mem (Ico_mem_nhdsLT d.pos) move)
  rwa [abs_sub_comm s d.T,abs_of_pos (sub_pos.mpr hs.2)] at e

theorem Budget.core_motion_at (w : Budget) (i : Family) {k : ℝ} (hk : 0 < k) {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P}
      {q₀ : Chart} {a b : Strip.Point 2} {t₀ κ c A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      ∀ {e₀ : PressureRows.Eigen} {U₀ : State}, BranchBounds e₀ U₀ R₀ H₀ →
      Source u q₀ t₀ ε c k A a b → q₀.e = e₀.scaled ε →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ R₀/2) →
      ∀ z, let d := h.trial z
      let y := h.center z
      ∀ s ∈ Ico 0 d.T, |d.q.Φ (d.F (atLabel s y)) - label (Y z)| < coreWidth i k w.Δ*ε^6 := by
  obtain ⟨C,hC,price⟩ := w.anchor_lipschitz_at i hR₀ hH₀
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), C*2*ε^44 < coreWidth i k w.Δ :=
    (show ContinuousAt (fun e : ℝ => C*2*e^44) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using coreWidth_pos i hk w.hΔ)
  filter_upwards [price,self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε motion he fee
  intro P u q₀ a b t₀ κ c A T Y h e₀ U₀ branch src row init z d y s hs
  have duration : d.T ≤ 2*ε^50 := (h.trial_time z).trans_le (h.duration z).2
  have upper := mul_le_mul_of_nonneg_left ((sub_le_self d.T hs.1).trans duration) hC.le
  refine (motion h branch src row init z s hs).1.trans_lt ?_
  change 0 < ε at he
  linarith only [upper,mul_lt_mul_of_pos_right fee (pow_pos he 6)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.anchor_lipschitz_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.core_motion_at
