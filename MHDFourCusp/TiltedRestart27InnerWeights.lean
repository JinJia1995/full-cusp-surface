import MHDFourCusp.TiltedRestart27StripRead
import MHDFourCusp.TiltedRestart27Limit

/-!
# Quantitative room for the minimizing pressure labels

The marked label has size at most ε^25. The shift of a pre-terminal
minimizer is controlled by the square root of a constant times ε^51.
Both stay strictly inside the common strip of radius ε^8.
-/
set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 220000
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
open PressureWord.Top.Joint.Collar (fixedEigen)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (tubeLow tubeHigh tubeLow_pos tubeHigh_pos)

theorem inner_radius {c C Δ : ℝ} (hc : 0 < c) (hC : 0 < C) (hΔ : 0 < Δ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε^8 ≤ Δ*ε^2 ∧ ε^25 ≤ ε^8/8 ∧
      C/c*(ε*(2*ε^50)) ≤ (ε^8/8)^2 := by
  have width : ∀ᶠ e in 𝓝 (0:ℝ), e^6 < Δ :=
    (show ContinuousAt (fun x : ℝ => x^6) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hΔ)
  have mark : ∀ᶠ e in 𝓝 (0:ℝ), e^17 < 1/8 :=
    (show ContinuousAt (fun x : ℝ => x^17) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have shift : ∀ᶠ e in 𝓝 (0:ℝ), C/c*(2*e^35) < 1/64 :=
    (show ContinuousAt (fun x : ℝ => C/c*(2*x^35)) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [self_mem_nhdsWithin,width.filter_mono nhdsWithin_le_nhds,
    mark.filter_mono nhdsWithin_le_nhds,shift.filter_mono nhdsWithin_le_nhds] with e he a b d
  change 0 < e at he
  refine ⟨he,?_,?_,?_⟩
  · linarith only [mul_lt_mul_of_pos_right a (pow_pos he 2)]
  · linarith only [mul_lt_mul_of_pos_right b (pow_pos he 8)]
  · linarith only [mul_lt_mul_of_pos_right d (pow_pos he 16)]

theorem inner_slices (b : Budget) (i : Family) {k : ℝ} (hk : 0 < k) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ξ : Space → State} {u : Development (perturbedProblem ε ξ)}
      {q : Chart} {l p : Strip.Point 2} {ρ κ c A t₀ : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q t₀ i ε κ b l p T Y),
      0 < ρ → l 0 = -ρ → p 0 = ρ → Source u q t₀ ε c k A l p →
      q.e = (fixedEigen i).scaled ε →
      (∀ y : Icc l p, dist (q.args (atLabel t₀ y)) (MHD.rest,0) ≤ M*ε) →
      ∀ z t, t ∈ Ico t₀ (t₀+T z) → ∀ m, Tube.Minimizes (h.spacingAt z t) ρ m →
      let r := ε^8
      let η := ε*(t₀+T z-t)
      let c₀ := tubeLow i k
      let C₀ := tubeHigh i b
      |h.label z| ≤ r/8 ∧ |m| ≤ r/4 ∧ r ≤ ρ ∧
      Tube.Slice (h.spacingAt z t) ρ c₀ C₀ η (h.label z) := by
  have hc := tubeLow_pos i hk
  have hC := tubeHigh_pos i b
  filter_upwards [inner_radius hc hC b.hΔ,b.anchor_motion i M,b.normal_slices i hk]
    with ε geo mark estimates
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
  have pin : |h.label z| ≤ r/8 := (mark h src row init z).1.trans center
  have size : η ≤ ε*(2*ε^50) := mul_le_mul_of_nonneg_left
    (show t₀+T z-t ≤ 2*ε^50 by linarith only [ht.1,(h.duration z).2]) he.le
  have move : |m-h.label z| ≤ r/8 := by
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    rw [sq_abs]
    exact (tube.shift hm).trans
      ((mul_le_mul_of_nonneg_left size (div_pos hC hc).le).trans small)
  exact ⟨pin,by linarith only [move,pin,abs_sub_abs_le_abs_sub m (h.label z)],
    width.trans (d.right.trans_eq right),tube⟩

theorem half_radius {r : ℝ} (hr : 0 < r) {l : ℝ} (h : l ∈ Tube.Labels (r/2)) :
    l ∈ Ioo (-r) r :=
  ⟨by linarith only [h.1,hr],by linarith only [h.2,hr]⟩

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.inner_slices
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.half_radius
