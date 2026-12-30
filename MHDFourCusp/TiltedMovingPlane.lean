import MHDFourCusp.TiltedMovingMeasured

/-!
# C¹⁰ distance from the plane formation locus

Both the plane reference and the perturbed contact come from the same
Cauchy comparison. The elapsed contact time is converted to absolute
time before the zeroth order estimate.
-/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9100
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open FullBoundary (Development)
open FullCover (Angles)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.Linearized (timingData)
open MHD.PressureWord.Top.Joint.Fiber (atLabel CenteredPencil Source Budget)
open scoped ContDiff

theorem placement_ten (p : Setup) (i : Family) (v : Budget) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {l b : Strip.Point 2} {κ r L₀ : ℝ} {S : Angles → ℝ} {Y : Angles → Divergence.Point}
      (h : CenteredPencil u (chart u w p.ρ) (τ i-ε^50) i ε κ v l b S Y),
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      let B := box ε (τ i) p.label
      (∃ n I Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          I Z p.J (p.O i) p.n₀ A W X B u w) →
      Dilation.Measured B (chart u w p.ρ) w 13 L₀ →
      0 < r → Icc l b ⊆ Icc B.lo B.hi → l 0 = -r → b 0 = r →
      (∀ j : Fin 2, l j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      let time := fun y => B.start + S y
      let place := fun y => PressureRows.label (Y y)
      ContDiff ℝ 11 time ∧ ContDiff ℝ 10 h.label ∧ ContDiff ℝ 10 place ∧
      (∀ z : Angles, ∀ j : ℕ, j ≤ 10 →
        ‖iteratedFDeriv ℝ j (fun y => time y-τ i) z‖ ≤ ε^16 ∧
        ‖iteratedFDeriv ℝ j (fun y => place y-x i) z‖ ≤ ε^16) ∧
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j (fun y => time y-τ i) z‖) +
      (∑ j ∈ Finset.range 11, ⨆ z : Angles, ‖iteratedFDeriv ℝ j (fun y => place y-x i) z‖)
        ≤ ε^2 := by
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, Leading.shift i p.L p.ρ * ε < i.k/2 :=
    (show ContinuousAt (fun r : ℝ => Leading.shift i p.L p.ρ * r) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using half_pos i.k_pos)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,fee.filter_mono nhdsWithin_le_nhds,
    p.placement i v (firstCost i p.L p.ρ (p.M i)),measured_angular i v p.ρ p.L (p.M i),
    sum_comparison] with ε he small motion rates total
  intro N q F p₀ P T U τ a x d ξ u w t l b κ r L₀ S Y h cell strip gap B high low
    hr sub left right lo up time place
  obtain ⟨n,I,Z,A,W,X,c⟩ := high
  have src := (c.fixed_source ⟨he.1,he.2.le⟩ small.le low).restrict sub
  have started : 0 < B.start :=
    (by norm_num : (0:ℝ) < 73).trans_le ((cell.ready.formation.late i).trans
      (cell.time.control (interior_subset (cell.time.last i))).1.1.le)
  have start := left_mem_Icc.mpr B.time
  have at₀ := motion h cell strip gap src (fun y => (c.points _ start y (sub y.property)).first)
  obtain ⟨smooth,label,pos,bounds⟩ := rates h c low started hr sub left right lo up
  have close := pressure_graph_comparison (τ := τ i) he h.duration at₀
    (fun z j hj top => ⟨(bounds z j hj top).1,(bounds z j hj top).2.2⟩)
  exact ⟨contDiff_const.add smooth,label,pos,close,total close⟩

#print axioms placement_ten
end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
