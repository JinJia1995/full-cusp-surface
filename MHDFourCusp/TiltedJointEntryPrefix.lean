import MHDFourCusp.TiltedJointEntryCut
import MHDFourCusp.TiltedJointEntryProfiles
import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.TiltedJointReachEntry
import MHDFourCusp.PressureChartGermTransfer

/-!
# Entering a maximal tilted history from the original Cauchy chart

A representative of the same position germ inherits the state, first
derivatives and smoothness used in the energy estimate. After the initial
comparison the only prefix input left is the actual positive-time
regularity and the collar estimate on that very representative.
-/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles Slope)
open PressureEnergy (Box event)
open CartesianEnergy (perturbedProblem)
open MHDFourCusp.Terminal (Reference)
open MHDFourCusp.Terminal.ClockVariation (Fits)
open MHDFourCusp.Terminal.EntranceCell (HighCell chart rangeSet MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.OrderChoice (Setup)
open MHDFourCusp.Terminal.EntranceCell.Dilation (Measured)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (position)
open Fiber (uniformClockCost torusProfile)
open Cut (entryBox canonicalCut)

/-- The same fixed low price is admissible for the two-order and
thirteen-order tests. It is independent of the terminal energy order. -/
def budget (L C : ℝ) : ℝ := uniformClockCost 13 (max L (C+1))

theorem budget_nonneg {L : ℝ} (hL : 1 ≤ L) (C : ℝ) : 0 ≤ budget L C := by
  unfold budget uniformClockCost
  exact mul_nonneg (by positivity) ((zero_le_one.trans hL).trans (le_max_left _ _))

theorem prefix_inputs (p : Setup) (i : Family) {n N : ℕ} {r E : ℝ} (A Δ : ℝ)
    (hN : 23 ≤ N) (hn : N ≤ n) (hr : 0 < r) (hE : 0 < E) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {Y Z W X L C : ℝ} {q : ℕ}
      {U : PlaneRays.Profile} {τ a x : Family → ℝ}
      {ξ : PressureEnergy.Space → State} {u : Development (perturbedProblem ε ξ)}
      {w : Reference ε 1 p.R U τ a x i} {B : Box} {φ : Point → ℝ}
      {G L₁ H₁ c Λ ν₀ d T ρ Y₀ : ℝ} {cut : ℝ → ℝ} {v : Slope},
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      Fits ε (τ i) p.δ B → Measured B (chart u w p.ρ) w 13 L →
      B.On (fun t => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) t).2.2‖ ≤ (C+1)*ε^2) →
      (∀ y ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start y)] (chart u w p.ρ).Φ) →
      LowerMatrix.Plan G L₁ H₁ c Λ ν₀ Δ → LowerMatrix.Profile cut (Δ*ε^2) →
      ε*d ≤ 1/12 → ‖v‖ ≤ d → ∀ (z : Angles) (hw : 0 < Δ*ε^2) (hT : 0 < T),
      let k := canonicalCut (position (chart u w p.ρ) φ) B (Cartesian.time 2)
        (torusProfile z d v) cut N ν₀ ε
      (∀ s (hs : s ∈ Ico 0 T), let b := entryBox hw hs.1
        b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) ∧ k.CollarJets b Y₀) →
      k.PrefixInputs B hw hT (rangeSet (p.κ i) stateRadius) ε r p.J
        (budget L C) ρ (budget L C) E Y₀ := by
  have margin : ∀ᶠ ε : ℝ in 𝓝 0, Δ*ε^2 < p.δ :=
    (show ContinuousAt (fun e : ℝ => Δ*e^2) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using p.label)
  filter_upwards [uniform_entry p i A Δ hN hn hr hE,margin.filter_mono nhdsWithin_le_nhds]
    with ε start width
  intro Y Z W X L C q U τ a x ξ u w B φ G L₁ H₁ c Λ ν₀ d T ρ Y₀ cut v
    cell fit low res germ plan prof hs hv z hw hT k regular
  let b := entryBox hw hT.le
  let f := position (chart u w p.ρ) φ
  have sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi := by
    rw [fit.left,fit.right]
    exact CartesianEnergy.cells width.le
  have same (y) (hy : y ∈ Icc B.lo B.hi) :
      SameChartGerm (chart u w p.ρ) f (event B.start y) :=
    ⟨rfl,germ y hy,EventuallyEq.rfl⟩
  have sm := cell.strip.smooth B.start (left_mem_Icc.mpr B.time)
  have matched : MatchesFace B (chart u w p.ρ) B f :=
    ⟨rfl,rfl,fun y hy => (same y hy).state (sm y hy)⟩
  have smooth (y : Cell b) : Smooth f (event B.start y) :=
    (same y (sub y.property)).smooth (sm _ (sub y.property))
  obtain ⟨incoming,osc,region,words,energy⟩ :=
    start cell fit low res matched rfl smooth rfl rfl rfl plan prof hs hv z
  exact ⟨incoming,regular,Or.inl osc,region,
    fun y β hβ => words y β (hβ.trans (by decide : 2 ≤ 13)),words,energy.le⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.budget_nonneg
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.prefix_inputs
