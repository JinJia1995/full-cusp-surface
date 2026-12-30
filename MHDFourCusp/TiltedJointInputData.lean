import MHDFourCusp.TiltedJointBalance
import MHDFourCusp.TiltedJointEntryBox
import MHDFourCusp.TiltedRowCurvature
import MHDFourCusp.TiltedMinimumBudget
import MHDFourCusp.SmallCoefficient
import MHDFourCusp.LowerMatrixUnits

/-!
# Quantities evaluated on a single tilted prefix

The entrance calculation and the positive-spacing argument use the
same canonical cut, fields, derivatives and energy. Keep their common
definitions below both proofs in the dependency graph.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Chart)
open Divergence (dt)
open LowerMaterial
open Recovery.Product

def canonicalCut (q : Chart) (B : Box) (t : Point →L[ℝ] ℝ) (ψ : Point → ℝ) (cut : ℝ → ℝ)
    (N : ℕ) (ν₀ ε : ℝ) : Cut :=
  ⟨q,t,B.start • dt,lowerLapse ψ ε,cut,ν₀/ε,N⟩

def normalizedTrace (k : Cut) (ε : ℝ) := LowerMatrix.normalized ε ∘ state k.q ∘ k.F

/-- If a segment point is in the cell, its control is recovered from
the energy. Outside the cell just the indicated second derivative is
needed, not an energy on an enlarged box. -/
def ExteriorJets (k : Cut) (b : Box) (ε ρ V : ℝ) : Prop :=
  ∀ s ∈ Icc b.start b.stop, ∀ z : Cell b, ∀ i : Index, i ≠ none →
    ∀ a ∈ Icc (-1:ℝ) 1,
      let x := event s z
      let y := spacingSegment x i (k.q.J (k.F x)) ρ a
      (¬ ∃ u : Cell b, y = event s u) →
        Smooth k.q (k.F y) ∧ ‖jet [i,i] (k.normalizedTrace ε) y‖ ≤ V

/-- The two normal signs on the actual closed spatial cell. -/
def WallSigns (k : Cut) (b : Box) : Prop :=
  ∀ s ∈ Icc b.start b.stop,
    (∀ y : Cell b, y.val 0 = b.lo 0 → step (some 0) (k.q.J ∘ k.F) (event s y) ≤ 0) ∧
    (∀ y : Cell b, y.val 0 = b.hi 0 → 0 ≤ step (some 0) (k.q.J ∘ k.F) (event s y))

/-- A single exterior bound on the union of both transition sets. -/
def CollarJets (k : Cut) (b : Box) (B : ℝ) : Prop :=
  ∀ s ∈ Icc b.start b.stop, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 ∨ b.slope z ≠ 0 →
    ∀ α : Word, 0 < α.length → α.length ≤ k.N →
      ‖pulledStateJet k.q k.F α (event s z)‖ ≤ B ∧
      ‖pulledPositionJet k.q k.F α (event s z)‖ ≤ B

/-- Physical estimates still needed on each regular prefix. All energy
and central jet data here are at time zero. The spatial input can be
purely an entrance oscillation: curvature and a low section then follow
from the incoming face and the second order drift from the mass estimate.
The older wall and exterior alternatives are also accepted. -/
structure PrefixInputs (k : Cut) (B : Box) {w T : ℝ} (hw : 0 < w) (hT : 0 < T)
    (K : Set Q) (ε r D V ρ B₀ E Y : ℝ) : Prop where
  incoming : ∀ z ∈ Icc B.lo B.hi, let p := event B.start z
    SmallCoefficient.Low k.q p ε D ∧ dist (k.q.U p) MHD.rest ≤ r/2 ∧ ‖(state k.q p).2.1.2‖ ≤ 1/2
  regular : ∀ s (hs : s ∈ Ico 0 T), let b := entryBox hw hs.1
    b.On (fun x => ∀ᶠ y in 𝓝 x, Smooth k.q (k.F y)) ∧
    k.CollarJets b Y
  boundary :
    (∀ y z : Cell (entryBox hw hT.le), y.val 0 = z.val 0 →
      |k.q.J (event B.start y) - k.q.J (event B.start z)| ≤ ε^5) ∨
    ∀ s (hs : s ∈ Ico 0 T), let b := entryBox hw hs.1
      k.WallSigns b ∨ k.ExteriorJets b ε ρ (V+1)
  region : ∀ z : Cell (entryBox hw hT.le),
    Metric.closedBall (LowerMatrix.normalized ε (state k.q (event B.start z))) (ε^4) ⊆ K
  two : ∀ z : Cell (entryBox hw hT.le), ∀ β : Word, β.length ≤ 2 →
    ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ V
  initial : ∀ z : Cell (entryBox hw hT.le), ∀ β : Word, β.length ≤ 13 →
    ‖jet β (k.normalizedTrace ε) (event 0 z)‖ ≤ B₀
  energy : let b := entryBox hw hT.le
    k.energy b (cutMinimum b (k.q.J ∘ k.F)) 0 ≤ E

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
