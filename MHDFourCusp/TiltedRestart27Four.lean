import MHDFourCusp.TiltedChartPencil
import MHDFourCusp.TiltedJointEntrySource

/-!
# Choosing one angular radius before the pressure order

Only the low-order source comparison, flat initial rate and flat trace
constant occur in the angular price. The width and energy in both
budgets are chosen after this radius and before the amplitude. Thus
the four families can share the same physical development even when
each uses its own pressure order and label aperture.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis dy)
open Linearized (timingData)

def lowOrderSetup (L : Family → ℝ) (base : Family → Budget)
    (hL : ∀ i, 1 ≤ L i) (hJ : ∀ i, 0 < (base i).J₀) (i : Family) : Setup :=
    ⟨base i,i.k/2,(timingData i).curvature/4,L i,half_pos i.k_pos,
      div_pos (timingData i).curvature_pos (by norm_num),zero_lt_one.trans_le (hL i),hJ i⟩

theorem low_order_threshold (L B J : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) (hJ : ∀ i, 0 < J i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base : Family → Budget,
    ∀ same : ∀ i, (base i).B₀ = B i ∧ (base i).J₀ = J i,
      ∀ i, (lowOrderSetup L base hL (fun j => (hJ j).trans_eq (same j).2.symm) i).prices.threshold i ≤ P := by
  let low : Family → Prices := fun i =>
    ⟨i.k/2,(timingData i).curvature/4,2*L i,1,J i,B i+1,
      half_pos i.k_pos,div_pos (timingData i).curvature_pos (by norm_num),
      mul_pos two_pos (zero_lt_one.trans_le (hL i)),zero_le_one⟩
  let price := fun i => (low i).threshold i
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image price ⟨Family.leftFast,Finset.mem_univ _⟩
  refine ⟨max 1 (price j),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro P hP base same i
  have align :
      (lowOrderSetup L base hL (fun j => (hJ j).trans_eq (same j).2.symm) i).prices.threshold i =
        price i := by
    simp only [lowOrderSetup,Setup.prices,price,low,Prices.threshold,(same i).1,(same i).2]
  exact align.trans_le ((hj i (Finset.mem_univ _)).trans ((le_max_right _ _).trans hP))

theorem graphs_after_tilt (L B J A : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) (hJ : ∀ i, 0 < J i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = B i ∧ (base i).J₀ = J i) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {p : Problem 2 State} (u : Development p)
      (q : Family → Chart) (t₀ : Family → ℝ) (l h : Family → Strip.Point 2),
      (∀ j : Axis, p.period j = 2*Real.pi) →
      (∀ i : Family, |t₀ i-i.τ/ε| ≤ A i) → (∀ i, 0 < t₀ i) →
      (∀ i, ∀ j : Axis, Function.Periodic (q i).Φ ((2*Real.pi) • dy j)) →
      (∀ i, Source u (q i) (t₀ i) ε (i.k/2) ((timingData i).curvature/4) (L i) (l i) (h i)) →
      (∀ i, OpenPencil u (q i) (t₀ i) i ε P (base i) (tilted i) (l i) (h i)) →
      ∃ T X, FourGraphs u q t₀ ε P T X := by
  obtain ⟨P₀,hP₀,bound⟩ := low_order_threshold L B J hL hJ
  refine ⟨P₀,hP₀,?_⟩
  intro P hP base tilted same
  let w := lowOrderSetup L base hL (fun j => (hJ j).trans_eq (same j).2.symm)
  have fee (i : Family) : (w i).prices.threshold i ≤ P := bound P hP base same i
  filter_upwards [entrance_order A,eventually_all.mpr
    (fun i => (w i).cover i (fee i) (tilted i))] with ε order ready
  intro p u q t₀ l h periods near start per source trials
  let data := fun i => Classical.choice
    ((trials i).tested (w := w i) (start i) periods (per i) (source i))
  choose hi T X cap graph using fun i => ready i (data i)
  refine ⟨T,X,fun i => ⟨_,_,(data i).flat.pos,cap i,graph i⟩,?_⟩
  intro i j hij y z
  exact order i j hij _ _ _ _ (near i) (near j)
    ((data i).flat.pos.trans_le ((graph i).bounds y).1)
    (((graph j).bounds z).2.trans (cap j))

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.graphs_after_tilt

noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.PressureWord ClockVariation
open FullBoundary (Development)
open Regional (planeProblem)
open MHD.Linearized (timingData)
open CartesianEnergy (perturbedProblem)
open OrderChoice (Setup)
open MHD.PressureWord.Top.Joint.Fiber (OpenPencil FourGraphs Budget graphs_after_tilt)

theorem OrderChoice.Setup.measured_entrance (p : Setup) (L : Family → ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P' : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i),
      p.cell N q ε F p₀ P' T U τ a x d →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n Y Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          Y Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, |(B i).start-i.τ/ε| ≤ |(timingData i).σ| + 1) ∧
      (∀ i, 0 < (B i).start) ∧
      (∀ i, ∀ j : Fin 2, Function.Periodic (f i).Φ ((2*Real.pi) • PressureRows.dy j)) ∧
      ∀ i, MHD.PressureWord.Top.Joint.Fiber.Source u (f i) (B i).start ε (i.k/2)
        ((timingData i).curvature/4) (L i) (B i).lo (B i).hi := by
  have fee : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i : Family, Leading.shift i p.L p.ρ * ε < i.k/2 := by
    apply eventually_all.mpr
    intro i
    exact eventually_nhdsWithin_of_eventually_nhds
      ((show ContinuousAt (fun r : ℝ => Leading.shift i p.L p.ρ * r) 0 by fun_prop).eventually_lt
        continuousAt_const (by simpa using half_pos i.k_pos))
  filter_upwards [fee] with ε small
  intro N q F p₀ P' T U τ a x d ξ u w cell B f high low
  have started (i : Family) : 0 < (B i).start :=
    (by norm_num : (0:ℝ) < 73).trans_le ((cell.ready.formation.late i).trans
      (cell.time.control (interior_subset (cell.time.last i))).1.1.le)
  have near (i : Family) : |(B i).start-i.τ/ε| ≤ |(timingData i).σ| + 1 := by
    have ht := cell.time.near i
    change |τ i - (i.τ/ε + (timingData i).σ)| ≤ 1/4 at ht
    change |τ i - ε^50 - i.τ/ε| ≤ |(timingData i).σ| + 1
    apply abs_le.mpr
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,cell.time.short,
      pow_pos cell.time.pos 50,neg_le_abs (timingData i).σ,le_abs_self (timingData i).σ]
  have per (i : Family) (j : Fin 2) : Function.Periodic (f i).Φ ((2*Real.pi) • PressureRows.dy j) := by
    obtain ⟨_,_,_,_,_,_,c⟩ := high i
    have hper := c.strip.coordinate j
    rw [box_shift] at hper
    exact hper
  refine ⟨near,started,per,?_⟩
  intro i
  obtain ⟨_,_,_,_,_,_,c⟩ := high i
  exact c.fixed_source ⟨cell.time.pos,cell.time.small⟩ (small i).le (low i)

/-- This form uses the original low comparison of order 13, even when
the derivative order of the four high cells was chosen later. The
hypothesis on open pencils uses one underlying field and four clocks.
Their absolute entrance times and transverse periods come from that field. -/
theorem OrderChoice.Setup.graphs_from_measured (p : Setup) (L B₀ : Family → ℝ)
    (hL : ∀ i, 1 ≤ L i) :
    ∃ P₀ > (0:ℝ), ∀ P ≥ P₀, ∀ base tilted : Family → Budget,
    (∀ i, (base i).B₀ = B₀ i ∧ (base i).J₀ = p.K i) →
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {N q : ℕ} {F : ℝ} {p₀ P' : ℕ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {τ a x : Family → ℝ} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} (u : Development (perturbedProblem ε ξ))
      (w : ∀ i, Reference ε 1 p.R U τ a x i),
      p.cell N q ε F p₀ P' T U τ a x d →
      let B := fun i => box ε (τ i) p.label
      let f := fun i => chart u (w i) p.ρ
      (∀ i, ∃ n Y Z A W X,
        HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
          Y Z p.J (p.O i) p.n₀ A W X (B i) u (w i)) →
      (∀ i, Dilation.Measured (B i) (f i) (w i) 13 (L i)) →
      (∀ i, OpenPencil u (f i) (B i).start i ε P (base i) (tilted i) (B i).lo (B i).hi) →
      ∃ S X, FourGraphs u f (fun i => (B i).start) ε P S X := by
  let offset := fun i : Family => |(timingData i).σ| + 1
  obtain ⟨P₀,hP₀,cover⟩ :=
    graphs_after_tilt L B₀ p.K offset hL (fun i => (p.constants i).2.2.2.1)
  refine ⟨P₀,hP₀,?_⟩
  intro P hP base tilted costs
  filter_upwards [cover P hP base tilted costs,p.measured_entrance L] with ε solve ready
  intro N q F p₀ P' T U τ a x d ξ u w cell B f high low trials
  obtain ⟨near,started,per,source⟩ := ready u w cell high low
  exact solve u f (fun i => (B i).start) (fun i => (B i).lo) (fun i => (B i).hi)
    (fun _ => rfl) near started per source trials

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.graphs_from_measured
