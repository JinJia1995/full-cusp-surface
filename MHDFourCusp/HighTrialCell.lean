import MHDFourCusp.HighTrial
import MHDFourCusp.HighStartFace
import MHDFourCusp.HighRateData

/-!
# Passing the two initial estimates to any matching periodic chart

Equality of germs gives the initial collar estimate and the equality
of the two normalized masses. The same agreement also gives a
nonempty interval of physical existence by compactness of the face.
Thus both estimates on a trial interval and the physical continuation
test can be restricted to times strictly after the incoming face.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Set Filter Topology
open MHD MHD.PressureWord
open MHD.PressureEnergy (Box event)
open MHD.PressureEnergy.Solution (Bounds)
open MHD.CartesianEnergy (bottom top)
open LowerMatrix (normalized)
open ClockVariation (fraction)
open TerminalTrace (through)

variable {i : Family} {b B : Box} {f g : PressureRows.Chart} {v : ℝ → ℝ}
  {κ E D ν l c L R ε C M Y σ δ A K r : ℝ} {n : ℕ}

open Compression
open MHD.CartesianEnergy (perturbedProblem)
open FullBoundary (Development)
open MHD.PressureWord.Top (μ)
open ClockVariation (box)

structure Continuation (P₁ : FullBoundary.Problem 2 State) (B : Box) (f g : PressureRows.Chart)
    (i : Family) (ε A C W : ℝ) (n : ℕ) : Prop where
  face : MatchesFace B f B g
  position : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] f.Φ
  branch_eq : g.e = branch i ε
  solution : ∀ j, Function.Periodic g.u (B.shift j)
  coordinate : ∀ j, Function.Periodic g.Φ (B.shift j)
  trial : TrialEstimate P₁ B g i ε A C W n
  later : ∀ t ∈ Ioc B.start (B.start + (51/49)*ε^50), ∀ j > (0:ℝ),
    (∀ s ∈ Ico B.start t, s ∈ physicalPrefixes P₁ B g ∧ j ≤ μ B g s) →
    ∃ u ∈ physicalPrefixes P₁ B g, t < u

variable {ρ H V G I Z J Λ W X A₀ : ℝ} {n₀ q : ℕ} {τ a x : Family → ℝ}
  {U : PlaneRays.Profile} {ξ : PressureEnergy.Space → State}
  {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 R U τ a x i}

theorem HighCell.initial_test
    (h : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X B u w)
    (hn : 0 < n) (hu : ε ≤ 1) (ha : A ≤ A₀)
    (hm : MatchesFace B (chart u w ρ) B g) (hg : g.e = branch i ε)
    (t : ℝ) (ht : B.start ≤ t) (hs : (through B t ht).On (Smooth g)) :
    SmallDensity.direct ε B g n B.start ≤ W ∧ Sobolev.Collar B g n A₀ B.start := by
  have ht₀ := left_mem_Icc.mpr B.time
  have hm' : MatchesFace B (chart u w ρ) (through B t ht) g :=
    ⟨hm.time,hm.cell,hm.state_germ⟩
  constructor
  · have hd := hm'.direct_eq h.strip.smooth hs hg rfl hn ε
    exact hd.trans_le ((SmallDensity.direct_bounds h.energy.top h.clock.scale.pos hu n ht₀).1.trans
      (h.direct _ ht₀))
  have hb := hm'.slice h.strip.smooth hs hg hn (h.derivatives.slices hn _ ht₀)
  exact fun α hα z hz _ => (hb α hα z hz).1.trans ha

theorem HighCell.slice_test_from_trial {hd : 0 < δ}
    (h : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X (box ε (τ i) hd) u w)
    (hn : 16 ≤ n) (hu : ε ≤ 1) (ha : A ≤ A₀) (hW : 0 < W)
    (mc : MassControl i κ (massRadius i ρ L κ M J) C)
    (hr : ReserveSmall i ε ρ L κ M J)
    (hc : CloseSlices i δ A₀ (ceiling C W) ε)
    (face : MatchesFace (box ε (τ i) hd) (chart u w ρ) (box ε (τ i) hd) g)
    (heq : g.e = branch i ε)
    (trial : TrialEstimate (perturbedProblem ε ξ) (box ε (τ i) hd) g i ε A₀ C W n) :
    SliceTest (perturbedProblem ε ξ) (box ε (τ i) hd) g i ε A₀ (ceiling C W) n := by
  have he := h.clock.scale.pos
  have h₀ := (h.reserve he hr).transfer face
  have localTest := trial.local_bound he hu heq mc h₀ hW
    (h.initial_test (by omega) hu ha face heq)
  exact hc rfl rfl hn localTest

theorem HighCell.extension {hd : 0 < δ}
    (h : HighCell n q ρ δ L κ M K H V G I Z J Λ n₀ A W X (box ε (τ i) hd) u w)
    (hn : 16 ≤ n) (hu : ε ≤ 1) (ha : A ≤ A₀) (hW : 0 < W)
    (mc : MassControl i κ (massRadius i ρ L κ M J) C)
    (hr : ReserveSmall i ε ρ L κ M J)
    (hc : CloseSlices i δ A₀ (ceiling C W) ε)
    (hg : Continuation (perturbedProblem ε ξ) (box ε (τ i) hd) (chart u w ρ) g
      i ε A₀ C W n) :
    Compression.Extension (perturbedProblem ε ξ) (box ε (τ i) hd) (chart u w ρ) g
      i ε A₀ (ceiling C W) n := by
  exact ⟨hg.face,hg.position,hg.branch_eq,
    h.slice_test_from_trial hn hu ha hW mc hr hc hg.face hg.branch_eq hg.trial,
    (h.progress_iff hg.face hg.position hg.branch_eq hg.solution hg.coordinate).mpr hg.later⟩

end MHDFourCusp.Terminal.EntranceCell
end
