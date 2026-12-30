import MHDFourCusp.TiltedChartMeasured
import MHDFourCusp.TiltedJointEntryLow

/-!
# The entry geometry before the choice of pressure order

The angular entry cost that fixes the size of the clock pencil must
itself be available before that pencil and the high order are chosen.
Use the independent comparison of order 13 on the actual Cauchy cell.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open OrderChoice (Setup)
open MHD.PressureWord.Top.Joint.Fiber (Source)
open PressureEnergy (Box)
open Dilation (Measured)

theorem HighCell.fixed_source {ε R ρ δ L κ M K H V G Y Z J Λ A W X L₀ : ℝ} {n q n₀ : ℕ}
    {i : Family} {B : Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {w : Reference ε 1 R U τ a x i}
    (c : HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
    (he : ε ∈ Ioc 0 1) (small : Leading.shift i L ρ * ε ≤ i.k/2)
    (low : Measured B (chart u w ρ) w 13 L₀) :
    Source u (chart u w ρ) B.start ε (i.k/2) ((timingData i).curvature/4) L₀ B.lo B.hi := by
  have start := left_mem_Icc.mpr B.time
  refine Source.of_comparison Regional.planeProj Regional.planeProj_trans w.Φ he.1 he.2
    (by decide : 3 ≤ 13) small (fun y => (c.points _ start y y.property).smooth)
    (fun y => (c.points _ start y y.property).germ) c.clock.entrance
    (fun y => c.curvature _ start y y.property)
    (fun y => (low.regular _ start y y.property).position) ?_
  intro y
  obtain ⟨p,hp⟩ := low.comparison _ start y y.property
  exact ⟨p,hp.position⟩

open Regional MHD.Pressure
open MHD.PressureRows (Selection)
open MHD.PressureWord (Word state jet)

/-- In particular the K used by Fiber.Setup may be chosen from the
low ordinary comparison constant independently of A, W and X. -/
theorem OrderChoice.Setup.fixed_source_orders (p : Setup) :
    ∃ L C : Family → ℝ, (∀ i, 1 ≤ L i ∧ 1 ≤ C i) ∧
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q n : ℕ} {F Y Z A W X : ℝ} {p₀ P : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {i : Family} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
      13 + 4 ≤ N → 320 + 206*13 ≤ q →
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t →
      PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      Source u (chart u w p.ρ) B.start ε (i.k/2) ((timingData i).curvature/4) (L i) B.lo B.hi ∧
      Measured B (chart u w p.ρ) w 13 (L i) ∧
      B.On (fun z => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) z).2.2‖ ≤ (C i+1)*ε^2) := by
  obtain ⟨L,C,cost,low⟩ := p.fixed_low_orders
  have fee : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Family, Leading.shift i p.L p.ρ * ε < i.k/2 := by
    apply eventually_all.mpr
    intro i
    exact eventually_nhdsWithin_of_eventually_nhds
      ((show ContinuousAt (fun r : ℝ => Leading.shift i p.L p.ρ * r) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos i.k_pos))
  refine ⟨L,C,cost,?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one,low,fee] with ε he data small
  intro N q n F Y Z A W X p₀ P T U τ a x d ξ u i w t B hN hq H strip gap fit cell
  have h := data hN hq H strip gap fit cell.toFixedCell.toIncoming.toCell
  exact ⟨cell.fixed_source he (small i).le h.1,h⟩

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.fixed_source
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.fixed_source_orders
