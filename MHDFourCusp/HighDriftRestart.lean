import MHDFourCusp.HighDriftProgress
import MHDFourCusp.HighCauchy

/-!
# Restart from the Cauchy cell

For a matched extension one needs a qualitative continuation test
only up to the upper bound for the remaining lifespan. A common step,
the two geometric margins and a compact coefficient range then follow.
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
  {M K H V G I Z Y J Λ A W X : ℝ} {n n₀ : ℕ} {B : Box} {g : PressureRows.Chart}

structure DriftReady (i : Family) (ε ρ δ L κ M Y : ℝ) : Prop where
  drift : DriftSmall i ε δ Y
  spectral : RangeSmall i ε ρ L κ M
  shift : Leading.shift i L ρ * ε ≤ i.k/50

theorem drift_ready (i : Family) (ρ L M Y : ℝ) (hd : 0 < δ) (hκ : 0 < κ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), DriftReady i ε ρ δ L κ M Y := by
  filter_upwards [drift_range_small i ρ L M Y hd hκ,tiny_shift i L ρ] with ε h k
  exact ⟨h.1,h.2,k⟩

theorem OrderChoice.Setup.drift_ready (p : OrderChoice.Setup) (Y : Family → ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i,
      DriftReady i ε p.ρ p.δ p.L (p.κ i) (p.M i) (Y i) :=
  eventually_all.mpr fun i =>
    EntranceCell.drift_ready i p.ρ p.L (p.M i) (Y i) p.label (p.spectral i).pos

/-- The trace cost Y is fixed before the smallness threshold.
The continuation test includes the physical realization of the
regular prefixes and their trace estimate with cost Y/ε. -/
theorem HighCell.restart
    (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (entrance : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hq : 54 ≤ q)
    (hm : DriftReady i ε ρ δ L κ M Y)
    (ha : MatchesFace B (chart u w ρ) B g)
    (hφ : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hc : Continues (perturbedProblem ε ξ) B g i ε Y) :
    Restartable i ε κ (Y/ε) (perturbedProblem ε ξ) B (chart u w ρ) g := by
  have ht := left_mem_Icc.mpr B.time
  have hp : 0 < μ B g B.start := by
    rw [ha.minimum_eq]
    obtain ⟨z,hz⟩ := (c.strip.minimum ht).1
    rw [← hz]
    exact (c.strip.smooth _ ht z z.property).valid.positive
  have hu := ha.minimum_eq.trans_le (initial_upper c.clock hm.shift)
  have hr := hc.restart h.time.pos hp hu
  apply c.toFixedCell.toIncoming.restart h entrance hg hd hf hq hm.drift hm.spectral ha hφ he hr
  intro s hs h₁
  obtain ⟨hs',hc',hu'⟩ := hs
  exact ⟨hc',hu' s (right_mem_Icc.mpr h₁)⟩

end MHDFourCusp.Terminal.EntranceCell
end
