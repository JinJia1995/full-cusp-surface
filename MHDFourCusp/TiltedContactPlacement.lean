import MHDFourCusp.TiltedContactPlane
import MHDFourCusp.TiltedContactMotion
import MHDFourCusp.HighCauchy

/-!
# Locating the pressure cusps on the common plane roof

All thresholds here are taken before ε and the perturbation. We use
the moving pressure label of the original central characteristic,
rather than identifying it with pressure zero at earlier times.
-/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 10000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional
open Cusp.FullAtlas
open FullBoundary (Development)
open MHD.PressureRows (Selection label)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Source Budget)
open ClockVariation (space_event)

namespace OrderChoice.Setup

variable (p : Setup)

private theorem last_ray (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {U : PlaneRays.Profile} {τ a x : Family → ℝ}
      {w : Reference ε 1 p.R U τ a x i}, EntranceTime ε p.C τ →
      PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      |w.ray (τ i-ε^50)| ≤ ε^25 ∧ ε^25 < p.δ := by
  have fee : ∀ᶠ ε in 𝓝 (0:ℝ), p.L*ε^27 < 1 :=
    (show ContinuousAt (fun e : ℝ => p.L*e^27) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  have label : ∀ᶠ ε in 𝓝 (0:ℝ), ε^25 < p.δ :=
    (show ContinuousAt (fun e : ℝ => e^25) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using p.label)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds,label.filter_mono nhdsWithin_le_nhds]
    with ε small tiny
  intro U τ a x w h hg
  have hq := h.point (interior_subset (h.last i)) p.range.2
    (by simpa only [abs_zero] using p.range.1.le : |(0:ℝ)| ≤ p.ρ)
  have ray : |w.ray (τ i-ε^50)| ≤ p.L*ε^2*(τ i-(τ i-ε^50)) := (hg.all _ hq).ray
  exact ⟨by linarith only [ray,mul_lt_mul_of_pos_right small (pow_pos h.pos 25)],tiny⟩

/-- A flat interval about the true plane point. The factor W may be
chosen arbitrarily before the smallness threshold. -/
theorem plane_plateau (i : Family) (W : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      ∀ X, |X-x i| ≤ W*ε^6 → T X = τ i := by
  have δ := p.label
  have hl := lo_pos i
  have room : ∀ᶠ ε in 𝓝 (0:ℝ), W*ε^6+2*ε^50 < lo i*p.δ^3/64 :=
    (show ContinuousAt (fun e : ℝ => W*e^6+2*e^50) 0 by fun_prop).eventually_lt
      continuousAt_const (by simp; positivity)
  filter_upwards [p.last_ray i,room.filter_mono nhdsWithin_le_nhds] with ε small fee
  intro N q F p₀ P T U τ a x d ξ u w t h g hg X hX
  have hs := interior_subset (h.time.last i)
  obtain ⟨low,tiny⟩ := small h.time hg
  have ray := center_travel h w hs
  apply full_entrance_flat h g hg p.label p.width hs (low.trans tiny.le)
  apply (abs_sub_le X (x i) _).trans
  rw [abs_sub_comm (x i)]
  linarith only [ray,hX,fee]

theorem placed_at_entry (i : Family) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      ∀ y : Strip.Point 2, ∀ X, |y 0| ≤ ε^25 →
      |X - (chart u w p.ρ).Φ (atLabel (τ i-ε^50) y)| ≤ ε^49 → |X-x i| ≤ ε^24 := by
  let C := price i p.ρ
  have tiny : ∀ᶠ ε in 𝓝 (0:ℝ), ε^25 + C*(ε^2/2) + C*(2*ε) + 2*ε^26 < 1 :=
    (show ContinuousAt (fun e : ℝ => e^25+C*(e^2/2)+C*(2*e)+2*e^26) 0 by fun_prop).eventually_lt
      continuousAt_const (by norm_num)
  filter_upwards [p.last_ray i,tiny.filter_mono nhdsWithin_le_nhds] with ε small fee
  intro N q F p₀ P T U τ a x d ξ u w t h g hg y X hy hx
  obtain ⟨low,hd⟩ := small h.time hg
  have hρ := p.range.1
  have hδ := p.width
  have hy' : |y 0| < p.ρ/2 := by linarith only [hy,hd,hδ,hρ]
  let s := τ i-ε^50
  have hs : s ∈ interior (Times ε τ i) := h.time.last i
  have h₁ := entrance_position_plane h g hg hs hy' (fun j => y j.succ)
  have stamp : atLabel (τ i-ε^50) y = event s (y 0) (fun j => y j.succ) := space_event s y
  rw [stamp] at hx
  have h₂ := plane_position_lipschitz h g hg (interior_subset hs)
    (hy'.le.trans (half_le_self hρ.le)) (low.trans (by linarith only [hd,hδ,hρ]))
  have h₃ := center_travel h w (interior_subset hs)
  have gap : |y 0-w.ray s| ≤ 2*ε^25 :=
    (abs_sub _ _).trans ((add_le_add hy low).trans_eq (two_mul _).symm)
  have gap' := mul_le_mul_of_nonneg_left gap (zero_le_one.trans (price_one i p.ρ))
  have cost := mul_lt_mul_of_pos_right fee (pow_pos h.time.pos 24)
  apply (abs_sub_le X ((chart u w p.ρ).Φ (event s (y 0) (fun j => y j.succ))) _).trans
  refine (add_le_add hx (abs_sub_le _ (w.Φ (s,y 0)) _)).trans ?_
  refine (add_le_add le_rfl (add_le_add h₁ (abs_sub_le _ (w.Φ (s,w.ray s)) _))).trans ?_
  refine (add_le_add le_rfl (add_le_add le_rfl (add_le_add (h₂.trans gap') h₃))).trans ?_
  dsimp only [C] at cost
  dsimp only [s]
  linarith only [cost]

/-- The actual longitudinal coordinate of the selected singular point
is within ε²⁴ of the original plane position. -/
theorem placement (i : Family) (v : Budget) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {l b : Strip.Point 2} {κ c k A : ℝ} {S : FullCover.Angles → ℝ} {Y : FullCover.Angles → Divergence.Point}
      (_z : CenteredPencil u (chart u w p.ρ) (τ i-ε^50) i ε κ v l b S Y),
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Source u (chart u w p.ρ) (τ i-ε^50) ε c k A l b →
      (∀ y : Icc l b, dist ((chart u w p.ρ).args (atLabel (τ i-ε^50) y)) (MHD.rest,0) ≤ M*ε) →
      ∀ θ, |PressureRows.label (Y θ)-x i| ≤ ε^24 := by
  filter_upwards [p.placed_at_entry i,v.anchor_motion i M] with ε place motion
  intro N q F p₀ P T U τ a x d ξ u w t l b κ c k A S Y z h g hg src init θ
  obtain ⟨hy,hx⟩ := motion z src rfl init θ
  exact place h g hg _ _ hy hx

end OrderChoice.Setup
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.plane_plateau
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.placement
