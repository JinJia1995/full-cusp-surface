import MHDFourCusp.TiltedMovingExpansion
import MHDFourCusp.TiltedContactTimes
import MHDFourCusp.TiltedRestart27Supported

/-!
# Four quantitative surfaces in the one perturbed development

The given support data are retained. In particular clocks, contact
points, labels and plane comparisons belong to one fixed development,
including when comparing two different angles and two different
families. The joint ordering includes the strict spacelike margin.
-/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 10500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Budget OpenPencil
  FourGraphs absoluteTime absolutePosition)
open Cauchy (OrderedEvents corrected_order)
open scoped ContDiff

/-- Applies to the very same four functions used in any roof or
physical contact argument. No replacement surfaces are selected. -/
theorem supported_timing (p : Setup) (v : Family → Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i)
      {S : Family → Angles → ℝ} {Y : Family → Angles → Divergence.Point}
      {κ : ℝ} {L : Family → ℝ},
      p.cell N q ε F p₀ P T U τ a x d →
      (∀ i, PlaneGap ε 1 p.R p.ρ p.L U τ a x i (w i) ∧
        ∃ t : Selection i ((w i).ch.state (τ i,a i)) (denom i ε),
          EntranceStrip N q p.ρ u d (w i) t) →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n I Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          I Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, ∃ l b : Strip.Point 2, ∃ r > (0:ℝ), Icc l b ⊆ Icc (B i).lo (B i).hi ∧
        l 0 = -r ∧ b 0 = r ∧ (∀ j : Fin 2, l j.succ = 0) ∧
        (∀ j : Fin 2, b j.succ = 2*Real.pi) ∧
        Nonempty (CenteredPencil u (f i) (B i).start i ε κ (v i) l b (S i) (Y i))) →
      let time := absoluteTime (fun i => (B i).start) S
      let place := absolutePosition Y
      let C := PlaneEndpoint.budget p.C + 3
      OrderedEvents time place ∧
      ∀ i : Family,
        let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
        let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
        ContDiff ℝ 11 (time i) ∧ ContDiff ℝ 10 (place i) ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j eT z‖ ≤ C*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ C*ε) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*C*ε ∧
        (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
        (∑ j ∈ Finset.range 11, ⨆ z : Angles,
          ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2 := by
  filter_upwards [eventually_all.mpr (fun i => p.placement_ten i (v i)),
    corrected_order (fun i => (timingData i).σ) (fun i => (timingData i).ξ)
      (PlaneEndpoint.budget p.C + 3)] with ε placement order
  intro N q F p₀ P T U τ a x d ξ u w S Y κ L cell strips B f high low supports time place C
  have one (i : Family) :
      let eT := fun y => time i y - (i.τ/ε + (timingData i).σ)
      let eX := fun y => place i y - (i.c*time i y + (timingData i).ξ)
      ContDiff ℝ 11 (time i) ∧ ContDiff ℝ 10 (place i) ∧
      (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
        ‖iteratedFDeriv ℝ j eT z‖ ≤ C*ε ∧ ‖iteratedFDeriv ℝ j eX z‖ ≤ C*ε) ∧
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eT z‖) +
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j eX z‖) ≤ 22*C*ε ∧
      (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
        ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖ ≤ ε^16) ∧
      (∑ j ∈ Finset.range 11, ⨆ z : Angles,
        ‖iteratedFDeriv ℝ j (fun y => time i y-τ i) z‖) +
      (∑ j ∈ Finset.range 11, ⨆ z : Angles,
        ‖iteratedFDeriv ℝ j (fun y => place i y-x i) z‖) ≤ ε^2 := by
    obtain ⟨l,b,r,hr,sub,left,right,lo,up,⟨h⟩⟩ := supports i
    obtain ⟨gap,t,strip⟩ := strips i
    obtain ⟨regT,_,regX,close,sum⟩ :=
      placement i h cell strip gap (high i) (low i) hr sub left right lo up
    obtain ⟨bound,all⟩ := plane_expansion ⟨cell.time.pos,cell.time.small⟩
      (cell.ready.formation.endpoints.close i) (regT.of_le (by decide)) regX close
    exact ⟨regT,regX,bound,all,close,sum⟩
  refine ⟨order time place ?_ ?_,one⟩
  · intro i z
    have h := ((one i).2.2.1 z 0 (by decide)).1
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h
  · intro i z
    have h := ((one i).2.2.1 z 0 (by decide)).2
    rwa [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at h

#print axioms supported_timing
end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
