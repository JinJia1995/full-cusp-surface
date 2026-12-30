import MHDFourCusp.HighDriftFace
import MHDFourCusp.HighRange

/-!
# The continuation criterion without extra geometric assumptions

One trace bound on every regular prefix propagates the spectral
range, the curvature and the two endpoint spacings. The time set
and its local continuation property still refer to an actual chart.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.FullBoundary
open MHD MHD.Pressure Regional Set Filter Topology
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open ClockVariation
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (μ)

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M K H V G I Z Y : ℝ} {n₀ : ℕ} {B : Box} {S : Set ℝ} {g : PressureRows.Chart}

theorem drift_range_small (i : Family) (ρ L M Y : ℝ) (hd : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), DriftSmall i ε δ Y ∧ RangeSmall i ε ρ L κ M :=
  (drift_small i Y hd).and (range_small i ρ L M hκ)

/-- The size of the compact set is supplied by the original Cauchy
cell, so the extension need not provide a separate range estimate. -/
theorem Incoming.restart (c : Incoming q ρ δ L κ M K H V G I Z n₀ B u w)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (entrance : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hq : 54 ≤ q)
    (hm : DriftSmall i ε δ Y) (hk : RangeSmall i ε ρ L κ M)
    (ha : MatchesFace B (chart u w ρ) B g)
    (hφ : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hr : TerminalTrace.Restart S (μ B g) B.start (B.start + 2*ε^50))
    (hp : ∀ s ∈ S, ∀ hs : B.start ≤ s,
      TerminalTrace.Controlled (TerminalTrace.through B s hs) g (fraction i*ε) (Y/ε) ∧
      ∀ z : Top.Cell B, ∃ d : Development (perturbedProblem ε ξ),
        g.graph (event s z) ∈ d.dom ∧ g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol) :
    Restartable i ε κ (Y/ε) (perturbedProblem ε ξ) B (chart u w ρ) g := by
  apply c.restart_of_range (E := stateBound i ρ L κ M) h entrance hg hd hf hm ha hφ he hr
  intro s hs h₁
  obtain ⟨hc,hu⟩ := hp s hs h₁
  have h₂ : s - B.start ≤ 2*ε^50 := sub_le_iff_le_add'.mpr (hr.bounds hs).2
  have hm' : MatchesFace B (chart u w ρ) (TerminalTrace.through B s h₁) g :=
    ⟨ha.time,ha.cell,ha.state_germ⟩
  have hr' := c.toCell.range_extension hq hk hm' hc h₂ hm.trace
  exact ⟨hc,fun z => ⟨hr' _ (right_mem_Icc.mpr h₁) z z.property,hu z⟩⟩

end MHDFourCusp.Terminal.EntranceCell
end
