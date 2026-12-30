import MHDFourCusp.TiltedCollarHistory
import MHDFourCusp.TiltedJointEntryPrefix

/-!
# All the inputs to the tilted estimate on any maximal history

The price of the low derivatives is fixed before m. The collar price
may depend on m but is independent of the tilt, the history, the choice
of the Cauchy perturbation and the amplitude. No positive-time bound on
the energy or lower bound on the spacing is used here.
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 10500
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology ClockVariation
open Cusp.FullCover (Angles Slope)
open MHD.PressureRows (Selection)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (lowerLapse)
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Cut (entryBox canonicalCut)
open MHD.PressureWord.Top.Joint.Fiber (torusProfile entranceClock)
open MHD.PressureWord.Top.Joint.EntryEnergy (budget stateRadius)
open Compression.Tilted (Lapse atlas)
open Dilation (Measured)

theorem OrderChoice.Setup.runs_inputs (p : OrderChoice.Setup) (i : Family)
    {m n : ℕ} (hm : 23 ≤ m) (hmn : m ≤ n) {r A C : ℝ} (hr : 0 < r)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (Δ P : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {N q : ℕ} {F Y Z W X η D L R : ℝ} {p₀ P' : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box}
      {G L₁ H₁ κ Λ ν₀ : ℝ} {cut : ℝ → ℝ},
      p.cell N q ε F p₀ P' T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      SideControl u w p.ρ p.δ Δ η A D C m B →
      Measured B (chart u w p.ρ) w 13 L →
      B.On (fun y => ∀ α : Word, α.length ≤ 13 →
        ‖(jet α (state (chart u w p.ρ)) y).2.2‖ ≤ (R+1)*ε^2) →
      LowerMatrix.Plan G L₁ H₁ κ Λ ν₀ Δ → LowerMatrix.Profile cut (Δ*ε^2) →
      ∀ (hw : 0 < Δ*ε^2),
      let b := entryBox hw (le_refl 0)
      let f := chart u w p.ρ
      ∀ (z : Angles) (d₀ : ℝ), d₀ ≤ P → ∀ v : Slope, ‖v‖ ≤ d₀ →
      let ψ := torusProfile z d₀ v
      ∀ (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (lapse : Lapse B (lowerLapse ψ ε))
        (c : ℝ) (φ : Point → ℝ) (S : ℝ) (hS : 0 < S), S ≤ 2*ε^50 →
        (∀ y ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start y)] f.Φ) →
        (∀ s ∈ Ico 0 S, (atlas f u.dom u.sol c sub lapse).Runs φ s) →
        let k := canonicalCut (Compression.Tilted.position f φ) B (Cartesian.time 2) ψ cut m ν₀ ε
        k.PrefixInputs B hw hS (rangeSet (p.κ i) stateRadius) ε r p.J (budget L R)
          1 (budget L R) 1 (collarBudget m A C) := by
  have slope : ∀ᶠ ε in 𝓝 (0:ℝ), ε*P < 1/12 :=
    (show ContinuousAt (fun ε : ℝ => ε*P) 0 by fun_prop).eventually_lt continuousAt_const
      (by norm_num)
  filter_upwards [p.history_regular i (show 4 ≤ m by omega) hA hC,
    EntryEnergy.prefix_inputs p i A Δ hm hmn hr zero_lt_one,
    self_mem_nhdsWithin,slope.filter_mono nhdsWithin_le_nhds] with ε passed start he small
  intro N q F Y Z W X η D L R p₀ P' τ a x T U d ξ u w t B G L₁ H₁ κ Λ ν₀ cut
    h g hg fit cell sides low res plan profile hw b f z d₀ hd v hv ψ sub lapse c φ S hS
    cap germ runs k
  change 0 < ε at he
  have hslope := (mul_le_mul_of_nonneg_left hd he.le).trans small.le
  refine start cell fit low res germ plan profile hslope hv z hw hS ?_
  have result := passed h g hg fit cell sides z d₀ v hslope hv hw sub lapse c φ S hS cap germ runs
  have changeClock : k.F = entranceClock B.start ε ψ := EntryEnergy.affine_entrance _ _ _
  intro s hs b'
  obtain ⟨regular,jets⟩ := result s hs
  constructor
  · rw [changeClock]
    exact regular
  · unfold Cut.CollarJets
    rw [changeClock]
    exact jets

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.runs_inputs
