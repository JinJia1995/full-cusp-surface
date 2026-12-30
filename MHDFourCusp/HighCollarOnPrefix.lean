import MHDFourCusp.HighCollarCauchyJets
import MHDFourCusp.HighCollarMotion
import MHDFourCusp.CollarCutLabel
import MHDFourCusp.CollarChartAmplitude

/-! Transfer the exterior Cartesian bound to the actual representative
on a physical trial prefix. The position agreement is the one already
required by Continuation; agreement of the packed state alone is not
used to fix the additive constant in the location. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.PressureWord (jet Word)
open MHD.PressureWord.TerminalTrace (through)
open PressureEnergy (Box)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open FullBoundary (Development)
open scoped ContDiff Topology

private theorem physical_graph_time (g : PressureRows.Chart) (s : ℝ) (z : PressureEnergy.Space) :
    Cartesian.time 2 (g.graph (PressureEnergy.event s z)) = s := by
  unfold PressureRows.Chart.graph
  rw [map_add,map_smul,show Cartesian.time 2 PressureRows.db = 0 from by
    simp [PressureRows.db,Divergence.dx,Cartesian.time,Cartesian.e],smul_zero,add_zero,
    ClockVariation.space_event,FullAtlas.time_event]

private theorem physical_graph_long (g : PressureRows.Chart) (s : ℝ) (z : PressureEnergy.Space) :
    Cartesian.longitudinal 2 (g.graph (PressureEnergy.event s z)) = g.Φ (PressureEnergy.event s z) :=
  g.graph_label _

set_option maxHeartbeats 1700000 in
theorem exterior_physical_prefix {i : Family} {ρ L V κ H R₁ : ℝ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ L₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {D r R F ζ B₀ m₀ : ℝ} {N q p₀ P n₀ : ℕ} {C' τ a x : Family → ℝ}
      {T : ℝ → ℝ} {U : PlaneRays.Profile} {d : Development (planeProblem ε)}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
      {g : PressureRows.Chart} {D₁ : ℝ},
      let B := ClockVariation.box ε (τ i) hd
      FourEntrances N q ε D r R ρ L ζ F p₀ P C' T U τ a x d →
      EntranceStrip N q ρ u d w t → PlaneGap ε 1 R ρ L U τ a x i w →
      Arrival N q F p₀ T U u → RegularCost.Reference N ε B₀ m₀ L₀ n₀ T U τ x →
      (∃ Z, Regional.Control ε Z V) → 260 ≤ q → m+9 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      ∀ b, ∀ hb : B.start < b,
      (∀ s ∈ Icc B.start b, ∀ z : PressureWord.Top.Cell B,
        ∃ d₁ : Development (perturbedProblem ε ξ),
          g.graph (PressureEnergy.event s z) ∈ d₁.dom ∧
          g.u =ᶠ[𝓝 (g.graph (PressureEnergy.event s z))] d₁.sol) →
      b-B.start ≤ 2*ε^50 → PressureWord.Top.Tube (through B b hb.le) g id rest κ R₁ D₁ (fraction i*ε) →
      ∀ s ∈ Ioc B.start b, ∀ z ∈ Icc B.lo B.hi, B.weight z < 1 ∨ B.slope z ≠ 0 →
      ∀ α : Word, α.length ≤ m →
        ‖jet α (PressureRows.Chart.normalizedState ε g.u) (g.graph (PressureEnergy.event s z))‖ ≤ C := by
  obtain ⟨A,hA,hMove⟩ := short_position_drift (R := R₁) hSpec
  let D₀ := 2*A+price i ρ
  obtain ⟨C,hC,hLocal⟩ := cauchy_collar_jets (V := V) (L := L) (D₀ := D₀) hSpec δ hd m
  refine ⟨C,hC,?_⟩
  intro L₀
  filter_upwards [hLocal L₀,Ioc_mem_nhdsGT zero_lt_one] with ε hlcl he
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t g D₁ B h entry hg arr ref hV hq hN hw hpos hbₑ b hb hPhys htime tube s hs z hz hout α hα
  let l := z 0
  let y : FullAtlas.Y 2 := fun j => z j.succ
  let p := g.graph (PressureEnergy.event s z)
  have hfit := box_fits he.1 (τ i) hd
  have hLabel : |l| ≤ δ := hfit.labels hz
  have hout' : δ/2 ≤ |l| := cutoff_collar_label hd (show B.χ = cutoff δ from rfl) hout
  have hl : |l| < ρ/2 := by
    have hρ := entry.size.1
    linarith only [hLabel,hw,hρ]
  have hStart : B.start ∈ interior (Times ε τ i) := h.time.last i
  have drift := hMove he.1 he.2 hbₑ tube htime s ⟨hs.1.le,hs.2⟩ ⟨z,hz⟩
  have entrance := entrance_position_plane h entry hg hStart hl y
  rw [← ClockVariation.space_event B.start z, ← (hpos z hz).eq_of_nhds] at entrance
  have hprice := zero_le_one.trans (price_one i ρ)
  have hDist : |Cartesian.longitudinal 2 p-w.Φ (B.start,l)| ≤ D₀*(ε^26+ε^49) := by
    rw [physical_graph_long]
    refine (abs_sub_le _ (g.Φ (PressureEnergy.event B.start z)) _).trans
      ((add_le_add drift entrance).trans ?_)
    dsimp only [D₀]
    nlinarith only [mul_nonneg hA (pow_nonneg he.1.le 26),
      mul_nonneg hprice (pow_nonneg he.1.le 49),mul_nonneg hprice (pow_nonneg he.1.le 26)]
  have hPt : Cartesian.time 2 p-B.start ∈ Ioc 0 (2*ε^50) := by
    rw [physical_graph_time]
    exact ⟨sub_pos.mpr hs.1,(sub_le_sub_right hs.2 _).trans htime⟩
  obtain ⟨_,hJets⟩ := hlcl h entry hg arr ref hV hq hN hw B.start hStart l hout' hLabel p hPt hDist
  obtain ⟨d₁,hin,hG⟩ := hPhys s ⟨hs.1.le,hs.2⟩ ⟨z,hz⟩
  have htp : 0 < Cartesian.time 2 p := by
    rw [physical_graph_time]
    have h0 : 0 < B.start :=
      (by norm_num : (0:ℝ)<73).trans_le
        ((h.ready.formation.late i).trans (h.time.control (interior_subset hStart)).1.1.le)
    exact h0.trans hs.1
  have eq : g.u =ᶠ[𝓝 p] u.sol := hG.trans (by
    filter_upwards [d₁.nhds_of_pos hin htp] with w hw
    exact ((arr.greatest d₁).2 hw).symm)
  have eg : PressureRows.Chart.normalizedState ε g.u =ᶠ[𝓝 p] scaledField ε u.sol :=
    eq.mono fun x hx => by simp only [PressureRows.Chart.normalizedState,scaledField,hx]
  rw [(PressureWord.jet_congr eg α).self_of_nhds]
  exact hJets α hα

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.exterior_physical_prefix
