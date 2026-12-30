import MHDFourCusp.HighRateProgress
import MHDFourCusp.HighDriftRestart

/-!
# Restart from the physical prefixes of a matched chart

Fix the collar constant and the energy budget before choosing the
amplitude. At each regular prefix we only test the last slice, and
only as long as the trial bounds on the duration and the rate hold.
The trace estimate needed for restart follows on the whole chart.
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

variable {ε D r R ρ L F ζ δ κ : ℝ} {N q p₀ P : ℕ} {C τ a x : Family → ℝ} {T : ℝ → ℝ}
  {U : PlaneRays.Profile} {i : Family} {d : Development (planeProblem ε)}
  {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
  {w : Reference ε 1 R U τ a x i} {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)}
  {M K H V G I Z Y J Λ A W X A₀ M₀ : ℝ} {n n₀ : ℕ} {B : Box} {g : PressureRows.Chart}

namespace Compression

structure Criterion (i : Family) (ε ρ δ L κ M K Y A₀ M₀ : ℝ) : Prop where
  ready : DriftReady i ε ρ δ L κ M Y
  progress : ∀ {P₁ : FullBoundary.Problem 2 State} {B : Box} {f g : PressureRows.Chart} {n : ℕ},
    ReadyFace i B f δ ε K → MatchesFace B f B g → 16 ≤ n →
    SliceTest P₁ B g i ε A₀ M₀ n → Progress P₁ B g ε → Continues P₁ B g i ε Y

theorem criterion (i : Family) (ρ L M K A₀ M₀ : ℝ) (hd : 0 < δ) (hκ : 0 < κ) :
    ∃ Y > (0:ℝ), ∀ᶠ ε in 𝓝[>] 0, Criterion i ε ρ δ L κ M K Y A₀ M₀ := by
  obtain ⟨Y,hY,hh⟩ := full_prefixes i δ hd K A₀ M₀
  refine ⟨Y,hY,?_⟩
  filter_upwards [hh,drift_ready i ρ L M Y hd hκ] with ε h hr
  exact ⟨hr,fun hf hm hn hs => (h hf hm hn hs).2.mp⟩

theorem criteria (p : OrderChoice.Setup) (A₀ M₀ : Family → ℝ) :
    ∃ Y : Family → ℝ, (∀ i, 0 < Y i) ∧ ∀ᶠ ε in 𝓝[>] 0, ∀ i,
      Criterion i ε p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (Y i) (A₀ i) (M₀ i) := by
  choose Y hY hh using fun i =>
    criterion i p.ρ p.L (p.M i) (p.K i) (A₀ i) (M₀ i) p.label (p.spectral i).pos
  exact ⟨Y,hY,eventually_all.mpr hh⟩

end Compression

theorem HighCell.restart_of_slices
    (c : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
    (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (entrance : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hq : 54 ≤ q)
    (hm : Compression.Criterion i ε ρ δ L κ M K Y A₀ M₀)
    (ha : MatchesFace B (chart u w ρ) B g)
    (hφ : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hr : Rates ε ρ K τ i (actualChart u w ρ t))
    (hn : 16 ≤ n)
    (hs : Compression.SliceTest (perturbedProblem ε ξ) B g i ε A₀ M₀ n)
    (hp : Compression.Progress (perturbedProblem ε ξ) B g ε) :
    Restartable i ε κ (Y/ε) (perturbedProblem ε ξ) B (chart u w ρ) g := by
  have hj := Compression.ReadyFace.of_cell h.time hf hd entrance.size.1 hr c.toCell hm.ready.shift
  exact c.restart h entrance hg hd hf hq hm.ready ha hφ he (hm.progress hj ha hn hs hp)

end MHDFourCusp.Terminal.EntranceCell
end
