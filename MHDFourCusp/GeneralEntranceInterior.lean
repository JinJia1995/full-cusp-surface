import MHDFourCusp.GeneralEntranceBothFaces

/-!
# The whole physical face lies strictly inside the comparison cylinders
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
local notation (name := entryInterior) "Σ₁" => Sample c i B J N k n

open FullBoundary (Development)
open PressureRows (Eigen)
open Cusp.FullAtlas (long_event)
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {e : Eigen} {δ : ℝ}

theorem actual_near (s : Σ₁) :
    ∀ᶠ y in 𝓝 s.physical, y ∈ Comparison.Cylinder c.W s.ε s.t s.x := by
  have hx : |Cartesian.longitudinal 2 s.physical-s.x| < c.W := by
    rw [physical,surfacePoint,long_event]
    exact (s.ready.inlet.original s.old).2.2.2.2.2
  have a := (Cartesian.time 2).continuous.continuousAt (x := s.physical)
  have b := ((Cartesian.longitudinal 2).continuous.continuousAt
    (x := s.physical)).sub (continuousAt_const (y := s.x))
  filter_upwards [continuousAt_const.eventually_lt a (show 0 < Cartesian.time 2 s.physical from s.actual.1),
    a.eventually_lt continuousAt_const
      (show Cartesian.time 2 s.physical < s.t-s.ε^50/2 from s.actual.2.1),
    b.abs.eventually_lt continuousAt_const hx] with y pos time close
  exact ⟨pos,time,close.le⟩

variable {s : Sample c i B J N k n}

theorem Attached.near_field (h : s.Attached v) (hk : 2 ≤ k) (he : e.ℓ = coord p) :
    ∀ᶠ y in 𝓝 ((s.full v e).graph s.target), ContDiffAt ℝ ∞ (s.full v e).u y := by
  have eq := h.germ hk he
  have graph := eq.graph.eq_of_nhds.trans (s.graph_at hk he)
  rw [graph]
  have same : (s.full v e).u =ᶠ[𝓝 s.physical] s.V := by
    rw [h.field]
    exact world_germ v (h.inside s.actual) s.actual.1
  filter_upwards [s.actual_near,same.eventuallyEq_nhds] with y hy near
  exact (s.smooth y hy).congr_of_eventuallyEq near

theorem Attached.open_face (h : s.Attached v) (hk : 2 ≤ k) (he : e.ℓ = coord p)
    (hd : 0 < δ) (hr : δ < s.ρ/2) :
    let f := s.full v e
    let b := s.face hd
    ∀ z ∈ Icc b.lo b.hi, ∀ᶠ y in 𝓝 (f.graph (PressureEnergy.event b.start z)),
      ContDiffAt ℝ ∞ f.u y := by
  intro f b z hz
  rw [s.face_target hd hr z hz]
  have h' : (s.onFace hd hr z hz).Attached v := h.atPoint _ _ _
  exact h'.near_field hk he

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.actual_near
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.near_field
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Attached.open_face
