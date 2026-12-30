import MHDFourCusp.TiltedChartPencil
import MHDFourCusp.RestartFromCauchyData

/-!
# Four graphs on the greatest development selected by the Cauchy theorem

This reduction retains the order of the Cauchy quantifiers. In particular
the four flat budgets are chosen before the common normalized tilt, the
tilted budgets before the amplitude, and the perturbation last. The
remaining hypothesis concerns ordinary open pressure trials, not the
existence of a terminal graph, of a contact label, or of a smooth solution
on a singular slice.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary Set Filter Topology MHD MHD.PressureWord ClockVariation
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem Arrival Localized SmallData)
open OrderChoice (Setup)
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Fiber (Source OpenPencil FourGraphs Budget)

theorem HighCell.graph_source {ε R ρ δ L κ M K H V G Y Z J Λ A W X : ℝ} {n q n₀ : ℕ}
    {i : Family} {B : PressureEnergy.Box} {τ a x : Family → ℝ} {U : PlaneRays.Profile}
    {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
    {w : Reference ε 1 R U τ a x i}
    (c : HighCell n q ρ δ L κ M K H V G Y Z J Λ n₀ A W X B u w)
    (he : 0 < ε) (hu : ε ≤ 1) (hn : 3 ≤ n) (small : Leading.shift i L ρ * ε ≤ i.k/2) :
    Source u (chart u w ρ) B.start ε (i.k/2) ((timingData i).curvature/4) A B.lo B.hi := by
  have start := left_mem_Icc.mpr B.time
  refine Source.of_comparison Regional.planeProj Regional.planeProj_trans w.Φ he hu hn small
    (fun y => (c.points _ start y y.property).smooth)
    (fun y => (c.points _ start y y.property).germ) c.clock.entrance
    (fun y => c.curvature _ start y y.property)
    (fun y => (c.derivatives.regular _ start y y.property).position) ?_
  intro y
  obtain ⟨p,hp⟩ := c.derivatives.comparison _ start y y.property
  exact ⟨p,hp.position⟩

namespace Compression

/-- This is the remaining implication on the specific Cauchy solution.
The same pressure chart and development occur on both sides. -/
def FromPencils (p : Setup) (N q : ℕ) (ε F : ℝ) (p₀ P : ℕ)
    (d : ℝ) (base tilted : Family → Budget) : Prop :=
  ∃ T U τ a x D, p.cell N q ε F p₀ P T U τ a x D ∧
    ∀ ξ, Localized ξ → SmallData N P ε ξ → (∀ z, Divergence.datumDiv ξ z = 0) →
    ∃ u : Development (perturbedProblem ε ξ), Arrival N q F p₀ T U u ∧
      ∃ w : ∀ i, Reference ε 1 p.R U τ a x i,
        let B := fun i => box ε (τ i) p.label
        let f := fun i => chart u (w i) p.ρ
        (∀ i, Icc (B i).start (B i).stop ⊆ physicalPrefixes (perturbedProblem ε ξ) (B i) (f i)) ∧
        ((∀ i, OpenPencil u (f i) (B i).start i ε d (base i) (tilted i) (B i).lo (B i).hi) →
          ∃ S X, FourGraphs u f (fun i => (B i).start) ε d S X)

/-- Only the estimates from the original Cauchy theorem are used for
the entire angular entrance. No dependence of the amplitude threshold
on the particular perturbation or on a selected tilt is allowed. -/
theorem CauchyFormationOrders.from_pencils {p : Setup} (h : CauchyFormationOrders p)
    {n : ℕ} (hn : p.n₀ ≤ n) (base : Family → Budget) (tol : ∀ i, 0 < (base i).J₀) :
    ∃ d₀ > (0:ℝ), ∀ d ≥ d₀, ∀ tilted : Family → Budget,
      ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), FromPencils p N q ε F p₀ P d base tilted := by
  obtain ⟨A,W,X,constants,orders⟩ := h n hn
  have hn₃ : 3 ≤ n := (show 3 ≤ 32 by decide).trans ((p.order .leftFast).size.trans hn)
  let price : Family → Fiber.Setup := fun i =>
    ⟨base i,i.k/2,(timingData i).curvature/4,A i,half_pos i.k_pos,
      div_pos (timingData i).curvature_pos (by norm_num),zero_lt_one.trans_le (constants i).1,tol i⟩
  let offset := fun i : Family => |(timingData i).σ| + 1
  obtain ⟨d₀,hd₀,cover⟩ := Fiber.graphs_of_pencils price offset
  refine ⟨d₀,hd₀,?_⟩
  intro d hd tilted N hN q hq
  obtain ⟨F,p₀,P,hF,hP,Y,_,ready⟩ := orders N hN q hq
  have fee : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Family, Leading.shift i p.L p.ρ * ε < i.k/2 := by
    apply eventually_all.mpr
    intro i
    exact eventually_nhdsWithin_of_eventually_nhds
      ((show ContinuousAt (fun r : ℝ => Leading.shift i p.L p.ρ * r) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos i.k_pos))
  refine ⟨F,p₀,P,hF,hP,?_⟩
  filter_upwards [ready,fee,cover d hd tilted] with ε formed small solve
  obtain ⟨T,U,τ,a,x,D,I,Z,cell,run⟩ := formed
  refine ⟨T,U,τ,a,x,D,cell,?_⟩
  intro ξ loc sz div
  obtain ⟨u,arrival,w,entrance,inside,_⟩ := run ξ loc sz div
  refine ⟨u,arrival,w,?_⟩
  intro B f
  refine ⟨inside,?_⟩
  have started (i : Family) : 0 < (B i).start :=
    (by norm_num : (0:ℝ) < 73).trans_le ((cell.ready.formation.late i).trans
      (cell.time.control (interior_subset (cell.time.last i))).1.1.le)
  have near (i : Family) : |(B i).start-i.τ/ε| ≤ offset i := by
    have ht := cell.time.near i
    change |τ i - (i.τ/ε + (timingData i).σ)| ≤ 1/4 at ht
    change |τ i - ε^50 - i.τ/ε| ≤ |(timingData i).σ| + 1
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,cell.time.short,
      pow_pos cell.time.pos 50,neg_le_abs (timingData i).σ,le_abs_self (timingData i).σ]
  have per (i : Family) (j : Fin 2) : Function.Periodic (f i).Φ ((2*Real.pi) • PressureRows.dy j) := by
    have hper := (entrance i).2.strip.coordinate j
    rw [box_shift] at hper
    exact hper
  exact solve u f (fun i => (B i).start) (fun i => (B i).lo) (fun i => (B i).hi)
    (fun _ => rfl) near started per
    (fun i => (entrance i).2.graph_source cell.time.pos cell.time.small hn₃ (small i).le)

theorem four_cauchy_reduction :
    ∃ p : Setup, ∀ n ≥ p.n₀, ∀ base : Family → Budget, (∀ i, 0 < (base i).J₀) →
    ∃ d₀ > (0:ℝ), ∀ d ≥ d₀, ∀ tilted : Family → Budget,
      ∀ N ≥ n+10, ∀ q ≥ 320+206*n, ∃ (F : ℝ) (p₀ P : ℕ), 0 < F ∧ 0 < P ∧
        ∀ᶠ ε in 𝓝[>] (0:ℝ), FromPencils p N q ε F p₀ P d base tilted := by
  obtain ⟨p,_,_,h⟩ := four_from_cauchy
  exact ⟨p,fun _ hn => h.from_pencils hn⟩

end Compression
end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.HighCell.graph_source
#print axioms MHDFourCusp.Terminal.EntranceCell.Compression.four_cauchy_reduction
