import MHDFourCusp.HighCauchy
import MHDFourCusp.PressureChartGermTransfer
import MHDFourCusp.TiltedCollarProjection
import MHDFourCusp.CylinderBounds

/-!
# Two-sided regularity at the actual entrance and support of the transition

The incoming time is interior to the original entrance strip. This
supplies a single neighborhood on which all orders are smooth. The
statement also covers any new position representative with the original
entrance germ, even at the two ends of the shrinking cell.
-/
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary Set Filter Topology
open Cusp.Cartesian (time spaceProj)
open MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (atLabel)
open scoped ContDiff

theorem OrderChoice.Setup.open_entrance (p : OrderChoice.Setup) (i : Family) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      ∀ y ∈ Icc B.lo B.hi, ∀ᶠ z in 𝓝 (event B.start y), Smooth (chart u w p.ρ) z := by
  obtain ⟨r,M,read⟩ := reading i
  have radius := (p.spectral i).toRadius
  filter_upwards [eventually_small p.ρ p.L radius.pos read] with ε small
  intro N q F p₀ P τ a x T U d ξ u w t B h g hg fit y hy
  have ht : B.start ∈ interior (Times ε τ i) := by
    rw [fit.start]
    exact h.time.last i
  have hl := inner_label g.size.1 (abs_le.mp ((fit.labels hy).trans p.width))
  have times : ∀ᶠ z in 𝓝 (atLabel B.start y), time 2 z ∈ interior (Times ε τ i) :=
    (time 2).continuous.continuousAt.tendsto.eventually
      (isOpen_interior.eventually_mem (by rw [Collar.instant]; exact ht))
  have cont : Continuous (fun z : Point => |spaceProj 2 z 0|) :=
    ((continuous_apply 0).comp (spaceProj 2).continuous).abs
  have labels : ∀ᶠ z in 𝓝 (atLabel B.start y), |spaceProj 2 z 0| < p.ρ/2 :=
    cont.continuousAt.eventually_lt continuousAt_const (by simpa only [Collar.projected] using hl)
  change ∀ᶠ z in 𝓝 (atLabel B.start y), Smooth (chart u w p.ρ) z
  filter_upwards [times,labels] with z hz hlabel
  rw [← Collar.reconstruct z]
  change Smooth (chart u w p.ρ) (event (time 2 z) (spaceProj 2 z))
  rw [space_event]
  exact (at_label h g hg read radius small hz hlabel _).1.smooth

theorem change_position_open {q f : PressureRows.Chart} {x : Point}
    (row : q.e = f.e) (field : q.u = f.u) (position : q.Φ =ᶠ[𝓝 x] f.Φ)
    (smooth : ∀ᶠ z in 𝓝 x, Smooth f z) :
    (∀ᶠ z in 𝓝 x, Smooth q z) ∧ q.args x = f.args x := by
  have same {z : Point} (hz : q.Φ =ᶠ[𝓝 z] f.Φ) : SameChartGerm f q z :=
    ⟨row,hz,Eventually.of_forall fun _ => congrFun field _⟩
  refine ⟨?_,congrArg (fun w : Q => (w.1,w.2.1.2))
    ((same position).state smooth.self_of_nhds).eq_of_nhds⟩
  filter_upwards [position.eventuallyEq_nhds,smooth] with z he hs
  exact (same he).smooth hs

/-- The transition is tested using the derivative of the very same
cutoff squared that occurs in the energy. -/
theorem active_away {B : Box} {δ : ℝ} (hd : 0 < δ) (hc : B.χ = cutoff δ)
    {z : PressureEnergy.Space} (active : B.weight z < 1 ∨ B.slope z ≠ 0) :
    δ/4 ≤ |z 0| := by
  by_contra! hi
  have hlt : |z 0| < δ/2 := by linarith only [hi,hd]
  have near : B.χ =ᶠ[𝓝 (z 0)] fun _ => (1:ℝ) := by
    rw [hc]
    filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hlt] with y hy
    exact cutoff_one hd hy.le
  have value : B.χ (z 0) = 1 := near.eq_of_nhds
  have rate : deriv B.χ (z 0) = 0 := by rw [near.deriv_eq]; simp
  rcases active with hl|hr
  · simpa only [Box.weight,value,one_pow,lt_self_iff_false] using hl
  · exact hr (by rw [Box.slope,rate,mul_zero])

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.open_entrance
#print axioms MHDFourCusp.Terminal.EntranceCell.change_position_open
#print axioms MHDFourCusp.Terminal.EntranceCell.active_away
