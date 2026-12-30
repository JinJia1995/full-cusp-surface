import MHDFourCusp.FourTerminal
import MHDFourCusp.LowerMatrixEntrance
import MHDFourCusp.SmallMassFace
import MHDFourCusp.HighTraceBudget

/-!
# The two geometric margins at the entrance

On the pressure faces b = ±δ the lower bound for the spacing is
(lower i) δ². The second label derivative is bounded below throughout
the cell. These two bounds are fixed before ε. On a regular extension
of length at most 2ε⁵⁰ the trace error is at most ε⁵, even for a trace
cost Y/ε. Both margins therefore persist.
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
  {M K H V G I Z Y E : ℝ} {n₀ : ℕ} {B : Box} {S : Set ℝ} {g : PressureRows.Chart}

/-- These numerical inequalities do not involve the continuation. -/
structure DriftSmall (i : Family) (ε δ Y : ℝ) : Prop where
  trace : TerminalTrace.radius (fraction i*ε) (Y/ε) (2*ε^50) ≤ ε^5
  curvature : ε^5 < (Linearized.timingData i).curvature/2
  edge : ε^5 < lower i * δ^2

theorem drift_small (i : Family) (Y : ℝ) (hd : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), DriftSmall i ε δ Y := by
  have hs (a : ℝ) (ha : 0 < a) : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε^5 < a :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuousAt_id.pow 5).eventually_lt continuousAt_const (by simpa))
  filter_upwards [trace_radius_small i Y,
    hs _ (half_pos (Linearized.timingData i).curvature_pos),
    hs _ (mul_pos (lower_pos i) (pow_pos hd 2))] with ε ht hc he
  exact ⟨ht,hc,he⟩

theorem positive_start (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (hf : Fits ε (τ i) δ B) : 0 < B.start := by
  rw [hf.start]
  have ht := (h.time.control (interior_subset (h.time.last i))).1.1
  exact (by norm_num : (0:ℝ) < 73).trans_le ((h.ready.formation.late i).trans ht.le)

theorem edge_margin {f : PressureRows.Chart} {b T : ℝ}
    (hf : Fits ε T δ B) (h : LowerMatrix.Face B f b)
    (z : PressureEnergy.Space) (hz : z ∈ Icc B.lo B.hi)
    (he : z 0 = B.lo 0 ∨ z 0 = B.hi 0) : b * δ^2 ≤ f.J (event B.start z) := by
  have hv : (z 0)^2 = δ^2 := by
    rcases he with he|he
    · rw [he,hf.left,CartesianEnergy.bottom_zero,neg_sq]
    · rw [he,hf.right,CartesianEnergy.top_zero]
  exact hv ▸ h z hz

namespace Incoming
variable (c : Incoming q ρ δ L κ M K H V G I Z n₀ B u w)
include c

/-- A positive entrance clock follows from the actual matched state,
including when the minimum is attained on more than one fibre. -/
theorem restart_clock (ha : MatchesFace B (chart u w ρ) B g)
    (h₀ : B.start ∈ S) (hb : S ⊆ Icc B.start (B.start + 2*ε^50))
    (hp : ∀ s ∈ S, Icc B.start s ⊆ S)
    (hn : ∀ j > (0:ℝ), ∃ r > (0:ℝ), ∀ s ∈ S, j ≤ μ B g s →
      min (B.start + 2*ε^50) (s+r) ∈ S) :
    TerminalTrace.Restart S (μ B g) B.start (B.start + 2*ε^50) := by
  have he := c.clock.scale.pos
  refine ⟨lt_add_of_pos_right _ (by positivity),h₀,?_,hb,hp,hn⟩
  rw [ha.minimum_eq]
  have ht := left_mem_Icc.mpr B.time
  obtain ⟨z,hz⟩ := (c.strip.minimum ht).1
  rw [← hz]
  exact (c.strip.smooth _ ht z z.property).valid.positive

/-- We use the spacing and curvature of the given Cauchy solution on
the common face. Neither estimate is a hypothesis on the new chart. -/
theorem restart_of_range (h : FourEntrances N q ε D r R ρ L ζ F p₀ P C T U τ a x d)
    (entrance : EntranceStrip N q ρ u d w t) (hg : PlaneGap ε 1 R ρ L U τ a x i w)
    (hd : δ ≤ ρ/4) (hf : Fits ε (τ i) δ B) (hm : DriftSmall i ε δ Y)
    (ha : MatchesFace B (chart u w ρ) B g)
    (hφ : ∀ z ∈ Icc B.lo B.hi, g.Φ =ᶠ[𝓝 (event B.start z)] (chart u w ρ).Φ)
    (he : g.e = branch i ε)
    (hr : TerminalTrace.Restart S (μ B g) B.start (B.start + 2*ε^50))
    (hp : ∀ s ∈ S, ∀ hs : B.start ≤ s,
      TerminalTrace.Controlled (TerminalTrace.through B s hs) g (fraction i*ε) (Y/ε) ∧
      ∀ z : Top.Cell B, state g (event s z) ∈ rangeSet κ E ∧
        ∃ d : Development (perturbedProblem ε ξ), g.graph (event s z) ∈ d.dom ∧
          g.u =ᶠ[𝓝 (g.graph (event s z))] d.sol) :
    Restartable i ε κ (Y/ε) (perturbedProblem ε ξ) B (chart u w ρ) g := by
  exact Restartable.of_drift (positive_start h hf) ha hφ he
    (c.curvature _ (left_mem_Icc.mpr B.time))
    (edge_margin hf (label_face h entrance hg hd hf))
    (hm.trace.trans_lt hm.curvature) (hm.trace.trans_lt hm.edge) hr hp

end Incoming

end MHDFourCusp.Terminal.EntranceCell
end
