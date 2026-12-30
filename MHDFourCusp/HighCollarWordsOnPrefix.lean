import MHDFourCusp.HighCollarOnPrefix
import MHDFourCusp.CollarPressureWords

/-! The exterior estimate on a genuine trial prefix. The upper bound
J ≤ 1 controls the inverse of the physical normal pressure derivative.
An upper bound for that derivative comes from the ordinary Cartesian
jet estimate, so no independent assumption on its range is needed. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology MHD MHD.Pressure Regional ClockVariation
open MHD.PressureRows (Selection)
open MHD.PressureWord
open MHD.PressureWord.TerminalTrace (through)
open PressureEnergy (Box)
open MHD.CartesianEnergy (Arrival perturbedProblem)
open FullBoundary (Development)
open scoped ContDiff Topology

set_option maxHeartbeats 1600000 in
theorem exterior_words_prefix {i : Family} {ρ L V κ H R₁ : ℝ}
    (hSpec : Radius i κ H) (δ : ℝ) (hd : 0 < δ) (n : ℕ) :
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
      (∃ Z, Regional.Control ε Z V) → 260 ≤ q → n+10 ≤ N → δ ≤ ρ/4 →
      (∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (PressureEnergy.event B.start z)] (chart u w ρ).Φ) →
      g.e = branch i ε →
      ∀ b, ∀ hb : B.start < b,
      (∀ s ∈ Icc B.start b, ∀ z : Top.Cell B,
        ∃ d₁ : Development (perturbedProblem ε ξ),
          g.graph (PressureEnergy.event s z) ∈ d₁.dom ∧
          g.u =ᶠ[𝓝 (g.graph (PressureEnergy.event s z))] d₁.sol) →
      b-B.start ≤ 2*ε^50 →
      Top.Tube (through B b hb.le) g id rest κ R₁ D₁ (fraction i*ε) →
      ∀ s ∈ Ioc B.start b, ∀ z ∈ Icc B.lo B.hi, B.weight z < 1 ∨ B.slope z ≠ 0 →
      ∀ α : Word, α.length ≤ n → ‖jet α (state g) (PressureEnergy.event s z)‖ ≤ C := by
  obtain ⟨M,hM,hPhys⟩ := exterior_physical_prefix (R₁ := R₁) (L := L) (ρ := ρ) (V := V) hSpec δ hd (n+1)
  let K := Metric.closedBall (MHD.rest,(0:PressureRows.Slopes)) κ
  have hK : IsCompact K := isCompact_closedBall _ _
  have hSpec' (v : PressureRows.Args) (hv : v ∈ K) :
      ContDiffAt ℝ ∞ (fixedSelection i).e.vector v := by
    have hc : dist v (MHD.rest,0) ≤ κ := hv
    exact (hSpec.spectral (hc.trans (by linarith only [hSpec.pos]))).vector
  obtain ⟨C,hC,hReturn⟩ := Ordinary.uniform_exterior_pressure hK hSpec' M n
  refine ⟨C,hC,?_⟩
  intro L₀
  filter_upwards [hPhys L₀,Ioc_mem_nhdsGT zero_lt_one]
    with ε hOuter he
  intro D r R F ζ B₀ m₀ N q p₀ P n₀ C' τ a x T U d ξ u w t g D₁ B h entry hg arr ref hV hq hN hw pos eq b hb phys duration tube s hs z hz hout α hα
  let b' := through B b hb.le
  let y := PressureEnergy.event s z
  have hS : s ∈ Icc b'.start b'.stop := ⟨hs.1.le,hs.2⟩
  have hreg := tube.smooth s hS z hz
  have hUpper : g.J y ≤ 1 := tube.upper s hS z hz
  have hArgs : g.args y ∈ K := tube.close s hS z hz
  have hCartesian := hOuter h entry hg arr ref hV hq (by omega) hw pos eq b hb phys duration tube s hs z hz hout
  exact hReturn g y ε he eq hreg hArgs hUpper hCartesian α hα

end MHDFourCusp.Terminal.EntranceCell
end
#print axioms MHDFourCusp.Terminal.EntranceCell.exterior_words_prefix
