import MHDFourCusp.TiltedCollarRegular
import MHDFourCusp.TiltedJointReachEntry
import MHDFourCusp.TiltedJointEntryMatch

/-!
# Smoothness and mixed words for the representative of a reached history

Every nonnegative time strictly below T belongs to a stage of the
atlas. This gives pointwise smoothness at the actual event on each
label. The open neighborhoods and the estimates on the supports of
the cutoff and its derivative come from the entrance and lateral disks.
-/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9500
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp FullBoundary MHD MHD.Pressure Regional Set Filter Topology ClockVariation
open Cusp.FullCover (Angles Slope)
open MHD.PressureRows (Selection Axis dy)
open MHD.CartesianEnergy (perturbedProblem)
open MHD.PressureEnergy (Box event)
open MHD.PressureWord
open MHD.PressureWord.Top (lowerLapse)
open MHD.PressureWord.Top.Joint
open MHD.PressureWord.Top.Joint.Cut (entryBox entryBox_cutoff)
open MHD.PressureWord.Top.Joint.Fiber (atLabel torusProfile entranceClock)
open Compression.Tilted (Lapse atlas sectionPoint sectionPoint_eq Represents)

theorem OrderChoice.Setup.history_regular (p : OrderChoice.Setup) (i : Family)
    {m : ℕ} (hm : 4 ≤ m) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {N q n : ℕ} {F Y Z W X η Δ D : ℝ} {p₀ P : ℕ}
      {τ a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
      {d : Development (planeProblem ε)} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {w : Reference ε 1 p.R U τ a x i}
      {t : Selection i (w.ch.state (τ i,a i)) (denom i ε)} {B : Box},
      p.cell N q ε F p₀ P T U τ a x d →
      EntranceStrip N q p.ρ u d w t → PlaneGap ε 1 p.R p.ρ p.L U τ a x i w →
      Fits ε (τ i) p.δ B →
      HighCell n q p.ρ p.δ p.L (p.κ i) (p.M i) (p.K i) (p.H i) (p.V i) (p.G i)
        Y Z p.J (p.O i) p.n₀ A W X B u w →
      SideControl u w p.ρ p.δ Δ η A D C m B →
      ∀ (z : Angles) (d₀ : ℝ) (v : Slope), ε*d₀ ≤ 1/12 → ‖v‖ ≤ d₀ →
      ∀ (hw : 0 < Δ*ε^2),
      let b := entryBox hw (le_refl 0)
      let f := chart u w p.ρ
      let ψ := torusProfile z d₀ v
      ∀ (sub : Icc b.lo b.hi ⊆ Icc B.lo B.hi) (lapse : Lapse B (lowerLapse ψ ε))
        (c : ℝ) (φ : Point → ℝ) (S : ℝ), 0 < S → S ≤ 2*ε^50 →
        (∀ y ∈ Icc B.lo B.hi, φ =ᶠ[𝓝 (event B.start y)] f.Φ) →
        (∀ s ∈ Ico 0 S, (atlas f u.dom u.sol c sub lapse).Runs φ s) →
        let Q := Compression.Tilted.position f φ
        let F₀ := entranceClock B.start ε ψ
        ∀ s (hs : s ∈ Ico 0 S), let b' := entryBox hw hs.1
          b'.On (fun x => ∀ᶠ y in 𝓝 x, Smooth Q (F₀ y)) ∧
          ∀ a ∈ Icc b'.start b'.stop, ∀ y ∈ Icc b'.lo b'.hi,
            b'.weight y < 1 ∨ b'.slope y ≠ 0 →
            ∀ α : Word, 0 < α.length → α.length ≤ m →
              ‖jet α (state Q ∘ F₀) (event a y)‖ ≤ collarBudget m A C ∧
              ‖jet α (Q.Φ ∘ F₀) (event a y)‖ ≤ collarBudget m A C := by
  filter_upwards [p.collar_regular i hm hA hC] with ε reg
  intro N q n F Y Z W X η Δ D p₀ P τ a x T U d ξ u w t B h g hg fit cell sides
    z d₀ v hslope hv hw b f ψ sub lapse c φ S hS cap germ runs Q F₀
  have per (j : Axis) : Function.Periodic Q.Φ ((2*Real.pi) • dy j) := by
    have shift : B.shift j = (2*Real.pi) • dy j := by
      rw [Box.shift,fit.right,fit.left,CartesianEnergy.top_y,CartesianEnergy.bottom_y,sub_zero]
      rfl
    rw [← shift]
    exact (runs 0 ⟨le_rfl,hS⟩).periodic j
  have traced (s : ℝ) (hs : s ∈ Ico 0 S) (y) (hy : y ∈ CartesianEnergy.cell (Δ*ε^2)) :
      Smooth Q (F₀ (atLabel s y)) := by
    have rep : Represents u.dom u.sol Q c (sectionPoint B (lowerLapse ψ ε) s y) :=
      (runs s hs).valid s ⟨hs.1,le_rfl⟩ ⟨y,hy⟩
    rw [sectionPoint_eq lapse,EntryEnergy.affine_entrance] at rep
    exact rep.smooth
  have full := reg h g hg fit cell sides z d₀ v hslope hv Q S cap rfl rfl per germ traced
  intro s hs b'
  have test (a) (ha : a ∈ Icc b'.start b'.stop) (y) (hy : y ∈ Icc b'.lo b'.hi) :=
    full a ⟨ha.1,lt_of_le_of_lt ha.2 hs.2⟩ y hy
  exact ⟨fun a ha y hy => (test a ha y hy).1,
    fun a ha y hy active =>
      (test a ha y hy).2 (active_away hw (entryBox_cutoff hw hs.1) active)⟩

end MHDFourCusp.Terminal.EntranceCell
end

#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.history_regular
