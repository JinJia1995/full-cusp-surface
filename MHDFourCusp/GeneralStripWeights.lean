import MHDFourCusp.TiltedRestart27InnerWeights
import MHDFourCusp.GeneralPencilMotion
import MHDFourCusp.GeneralStripContinuity

/-!
# Spacing around any moving minimum on the actual spectral branch
-/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel coreWidth coreWidth_pos)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (tubeLow tubeHigh tubeLow_pos tubeHigh_pos)

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem inner_slices_at (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ)
    {R₀ H₀ : ℝ} (hR₀ : 0 < R₀) (hH₀ : 0 < H₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e₀ : PressureRows.Eigen} {U₀ : State},
    BranchBounds e₀ U₀ R₀ H₀ → ∀ {ξ : Space → State} {u : Development (perturbedProblem ε ξ)}
      {q : Chart} {l p : Strip.Point 2} {ρ κ c A t₀ : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q t₀ i ε κ b l p T Y),
      0 < ρ → l 0 = -ρ → p 0 = ρ → Source u q t₀ ε c k A l p →
      q.e = e₀.scaled ε →
      (∀ y : Icc l p, dist (q.args (atLabel t₀ y)) (U₀,0) ≤ M*ε) →
      ∀ z t, t ∈ Ico t₀ (t₀+T z) → ∀ m, Tube.Minimizes (h.spacingAt z t) ρ m →
      let r := ε^8
      let η := ε*(t₀+T z-t)
      let c₀ := tubeLow i k
      let C₀ := tubeHigh i b
      |h.label z| ≤ r/8 ∧ |m| ≤ r/4 ∧ r ≤ ρ ∧
      Tube.Slice (h.spacingAt z t) ρ c₀ C₀ η (h.label z) := by
  have hc := tubeLow_pos i hk
  have hC := tubeHigh_pos i b
  filter_upwards [inner_radius hc hC b.hΔ,b.anchor_at i hR₀ hH₀,small_entry M hR₀,b.normal_slices i hk]
    with ε geo mark tiny₀ estimates e₀ U₀ branch
  intro ξ u q l p ρ κ c A t₀ T Y h rad left right src row init z t ht m hm r η c₀ C₀
  obtain ⟨he,width,center,small⟩ := geo
  let d := h.trial z
  let y := h.center z
  let s := t-t₀
  have hs : s ∈ Ico 0 d.T := ⟨sub_nonneg.mpr ht.1,by
    change t-t₀ < (h.trial z).T
    rw [h.trial_time,sub_lt_iff_lt_add,add_comm]
    exact ht.2⟩
  have dt : d.T-s = t₀+T z-t := by
    change (h.trial z).T-(t-t₀) = _
    rw [h.trial_time]
    ring
  have tube : Tube.Slice (h.spacingAt z t) ρ c₀ C₀ η (h.label z) := by
    unfold η
    rw [← dt]
    exact (estimates d rad left right src (h.trial_last z) y (h.zero z)).1 s hs
  have pin : |h.label z| ≤ r/8 := (mark h branch src row (fun y => (init y).trans tiny₀.le) z).1.trans center
  have size : η ≤ ε*(2*ε^50) := mul_le_mul_of_nonneg_left
    (show t₀+T z-t ≤ 2*ε^50 by linarith only [ht.1,(h.duration z).2]) he.le
  have move : |m-h.label z| ≤ r/8 := by
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    rw [sq_abs]
    exact (tube.shift hm).trans
      ((mul_le_mul_of_nonneg_left size (div_pos hC hc).le).trans small)
  exact ⟨pin,by linarith only [move,pin,abs_sub_abs_le_abs_sub m (h.label z)],
    width.trans (d.right.trans_eq right),tube⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.inner_slices_at
