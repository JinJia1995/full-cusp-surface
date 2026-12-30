import MHDFourCusp.TiltedJointInputData
import MHDFourCusp.GeneralFlowMaterial

/-!
# Entrance and boundary data on histories for variable fields
-/
set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 9600
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureEnergy (Box event)
open PressureRows (Chart)
open Divergence (dt)
open LowerMaterial
open Recovery.Product

/-- Physical estimates still needed on each regular prefix. All energy
and central jet data here are at time zero. The spatial input can be
purely an entrance oscillation: curvature and a low section then follow
from the incoming face and the second order drift from the mass estimate.
The older wall and exterior alternatives are also accepted. -/
structure FieldInputs (k : Cut) (B : Box) {w T : ℝ} (hw : 0 < w) (hT : 0 < T)
    (K : Set Q) (ε r D V ρ B₀ E Y : ℝ) : Prop where
  incoming : ∀ z ∈ Icc B.lo B.hi, let p := event B.start z
    SmallCoefficient.Low k.q p ε D ∧ fieldDistance (k.q.U p) ≤ r/2 ∧ ‖(state k.q p).2.1.2‖ ≤ 1/2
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
