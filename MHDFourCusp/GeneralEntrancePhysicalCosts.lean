import MHDFourCusp.GeneralEntranceScale
import MHDFourCusp.GeneralEntranceInputs
import MHDFourCusp.GeneralEntranceGaugePatch

/-!
# Physical and rescaled entrance estimates on a common face
-/
set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Entry
open Cusp Set Filter Topology Regional
open PressureWord (Point Index Word step jet jet_smooth jet_zero jet_cons jet_congr jet_linear normalIndex sideIndex)
open PressureWord.Ordinary (SmoothJetBound PositiveJetBound Bound)
open scoped ContDiff
open PlaneRays (X Profile Background)
open PlaneEquations (CharacteristicAt SolutionAt pulled amplitude weak)
open Interaction (spacing graph)
open Cusp.FullAtlas (event)
open PressureRows (db)
open Divergence (Field)
variable {c : PlaneBounds} {i : Family} {B J : ℝ} {N k n : ℕ}

namespace Sample
local notation (name := entryPrices) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen Chart)
open PressureEnergy (Box Space)
open PressureWord.Top (Cell)
open PressureWord.Top.Joint.Cut (FieldTrace)
open PressureWord.Top.Joint.Fiber (EntryWords)
open PressureWord.Top.Joint.EntryEnergy (FieldFace rateCost shift_ready shift_trace match_curvature)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open PressureWord.Hierarchy (curvature)
open FullBoundary (Development)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {u : State} {r δ ε η a κ τ : ℝ}

structure Prices where
  D : ℝ
  R : ℝ
  K : ℝ
  C : ℝ
  V : ℝ
  L : ℝ
  Z : ℝ
  hD : 0 ≤ D
  hK : 0 ≤ K
  hC : 0 ≤ C
  hV : 0 ≤ V
  hL : 0 ≤ L
  hZ : 0 ≤ Z

structure Initial (p : Prices) (i : Family) (u : State) (b : Box) (f : Chart)
    (κ δ ε η r a : ℝ) : Prop where
  rate : ReadyFace i b f δ ε p.K
  trace : FieldTrace κ i b f η p.V p.V
  curve : ∀ z ∈ Icc b.lo b.hi, κ ≤ curvature f (PressureEnergy.event b.start z)
  accurate : AccurateFace i b f ε p.C
  angular : ∀ z ∈ Icc b.lo b.hi,
    EntryWords f (PressureEnergy.event b.start z) p.Z (1*ε^53)
  fields : FieldFace b f η a p.D p.V p.L p.L 13 (spectralSet u r p.R)

variable {p : Prices} {b : Box} {f q : Chart} {A : ℝ}

theorem Initial.rescaled (h : Initial p i u b f κ δ ε η r a)
    (he : 0 < ε) (hη : ε ≤ η) : ReadyFace i b f δ η (rateCost i p.K ε η) :=
  shift_ready he hη p.hK h.rate

theorem Initial.fields_high (h : Initial p i u b f κ δ ε η r a)
    (hi : FaceJets b f η N A) : FieldFace b f η a p.D p.V p.L A N (spectralSet u r p.R) :=
  {h.fields with high := hi}

theorem Initial.transfer (h : Initial p i u b f κ δ ε η r a)
    (m : MatchesFace b f b q)
    (pos : ∀ y ∈ Icc b.lo b.hi, q.Φ =ᶠ[𝓝 (PressureEnergy.event b.start y)] f.Φ) :
    Initial p i u b q κ δ ε η r a := by
  refine ⟨h.rate.transfer m,h.trace.transfer m,fun z hz => ?_,h.accurate.transfer m,
    fun z hz => ?_,h.fields.transfer m pos⟩
  · rw [match_curvature m z hz]
    exact h.curve z hz
  · have eq : q.J =ᶠ[𝓝 (PressureEnergy.event b.start z)] f.J :=
      (m.state_germ z hz).mono fun _ hx => congrArg (fun y : PressureWord.Q => y.2.1.1) hx
    constructor
    · intro β hβ
      rw [(jet_congr eq β).eq_of_nhds]
      exact (h.angular z hz).ordinary β hβ
    · intro j β hβ
      have stepEq : step (some j.succ) q.J =ᶠ[𝓝 (PressureEnergy.event b.start z)]
          step (some j.succ) f.J := jet_congr eq [some j.succ]
      rw [(jet_congr stepEq β).eq_of_nhds]
      exact (h.angular z hz).angles j β hβ

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Initial.rescaled
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Initial.fields_high
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Initial.transfer
