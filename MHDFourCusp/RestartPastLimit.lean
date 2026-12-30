import MHDFourCusp.FixedAmplitudeRestart

/-! A positive duration uniform in the approaching slices gives
a physical Cartesian band beyond their limiting time. Each local
piece is a development of the original datum and is therefore
represented by the same greatest solution. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD
open Cusp.LocalConstruction (centerJoin)
open MHD.CartesianEnergy (perturbedProblem Ball)
open FullBoundary (Development Greatest SpeedBound)
open CollarRoof (longRoof patchZone)
open scoped ContDiff Topology

theorem physical_band_past_limit
    {ε η Ka r A a T L R : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1) (hη : 0 < η) (heη : ε ≤ η/4)
    (hηa : η ≤ Ka) (ball : Ball Ka) (hΩ : Metric.ball MHD.rest η ⊆ MHD.Ω)
    (hr : 0 < r) (hA : 0 ≤ A) (ha : 0 ≤ a) (hT : a < T) (m : ℕ)
    {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
    (hU : Greatest u)
    (hSpeed : SpeedBound (perturbedProblem ε ξ) MHD.metric (Metric.closedBall MHD.rest Ka) (7/4))
    (hRoof : ∀ s ∈ Ioo a T, ∀ c ∈ Icc L R, ∃ Q : ℝ → ℝ,
      (∀ x, 0 < Q x) ∧ (∀ x y, Q x-Q y ≤ |x-y|/2) ∧
      (∀ x, |x-c| ≤ r → s < Q x) ∧
      Cauchy.under (longRoof Q) ⊆ u.dom ∧
      MapsTo u.sol (Cauchy.under (longRoof Q)) (Metric.closedBall MHD.rest Ka))
    (hData : ∀ s ∈ Ioo a T, ∀ c ∈ Icc L R, ∀ z : Strip.Point 2, |z 0| ≤ 2*r →
      let p := centerJoin s c z
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall MHD.rest (η/4) ∧
        ContDiffAt ℝ ∞ u.sol p ∧
        ∀ α : PressureWord.Word, α.length ≤ m+6 →
          ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ A) :
    ∃ h > (0:ℝ), ∃ C ≥ (0:ℝ), ∀ t ∈ Icc T (T+h), ∀ x ∈ Icc L R, ∀ y : FullAtlas.Y 2,
      let p := FullAtlas.event t x y
      p ∈ u.dom ∧ ContDiffAt ℝ ∞ u.sol p ∧
        (∀ α : PressureWord.Word, α.length ≤ m →
          ‖PressureWord.jet α (scaledField ε u.sol) p‖ ≤ C) := by
  obtain ⟨S,hS,C,hC,hRestart⟩ :=
    fixed_amplitude_physical_restart he he₁ hη heη hηa ball hΩ hr hA m
  let h := min (S/4) (r/8)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have h₁ : h ≤ S/4 := min_le_left _ _
  have h₂ : h ≤ r/8 := min_le_right _ _
  let s := (max a (T-h)+T)/2
  have hx : max a (T-h) < T := max_lt hT (by linarith only [hh])
  have hs : s ∈ Ioo a T := by
    dsimp only [s]
    exact ⟨by linarith only [le_max_left a (T-h),hx],by linarith only [hx]⟩
  have hNear : T-h < s := by
    dsimp only [s]
    linarith only [le_max_right a (T-h),hx]
  refine ⟨h,hh,C,hC,?_⟩
  intro t ht x hx y p
  obtain ⟨Q,hQ,hSlope,hSlab,hOld,hOldBall⟩ := hRoof s hs x hx
  have hp : p ∈ patchZone s x r (3*h) := by
    change s < Cartesian.time 2 (FullAtlas.event t x y) ∧
      Cartesian.time 2 (FullAtlas.event t x y) <
        s+min (3*h) ((r-|Cartesian.longitudinal 2 (FullAtlas.event t x y)-x|)/2)
    rw [FullAtlas.time_event,FullAtlas.long_event,sub_self,abs_zero,sub_zero,add_min,lt_min_iff]
    exact ⟨hs.2.trans_le ht.1,by linarith only [hNear,ht.2,hh],
      by linarith only [hNear,ht.2,h₂,hh]⟩
  exact hRestart hQ hSlope (ha.trans_lt hs.1) (by linarith only [h₁,hh])
    hSlab u hU hOld hOldBall hSpeed (hData s hs x hx) p hp

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.physical_band_past_limit
