import MHDFourCusp.GeneralEntranceFace

/-!
# The actual compression, curvature and normalized trace on one face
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
local notation (name := entryReady) "Σ₁" => Sample c i B J N k n

open PressureRows (Eigen)
open PressureWord.Top.Joint.Cut (FieldTrace)
open MHDFourCusp.Terminal.EntranceCell.Compression (ReadyFace)
open PressureWord.Hierarchy (curvature)
open PressureWord.LowerMatrix (normalized)

structure FaceData (s : Σ₁) (e : Eigen) {δ : ℝ} (hd : 0 < δ) (K A : ℝ) : Prop where
  positive : 0 < (s.face hd).start
  ready : ReadyFace i (s.face hd) (s.chart e) δ s.ε K
  trace : FieldTrace (reserve B J) i (s.face hd) (s.chart e) s.ε A A
  curve : ∀ z ∈ Icc (s.face hd).lo (s.face hd).hi,
    reserve B J ≤ curvature (s.chart e) (PressureEnergy.event (s.face hd).start z)
  central : ∀ z ∈ Icc (s.face hd).lo (s.face hd).hi, z 0 = 0 →
    let v := (s.chart e).J (PressureEnergy.event (s.face hd).start z)
    (49/50)*i.k*s.ε^51 ≤ v ∧ v ≤ (51/50)*i.k*s.ε^51

variable {e : Eigen} {u : State} {r : ℝ}

theorem Window.faces (w : Window i e u r) (c : PlaneBounds) (hB : 0 < B) (hJ : 1 < J)
    (hk : 4 ≤ k) (hN : 3 ≤ N) (hn : 105 ≤ n) :
    ∃ K ≥ (0:ℝ), ∃ A ≥ (0:ℝ),
    ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ hd : 0 < δ, ∀ᶠ ε in 𝓝[>] (0:ℝ),
      ∀ s : Sample c i B J N k n, s.ε = ε → dist (background s.b) u ≤ r/2 →
        δ < s.ρ/2 → s.FaceData e hd K A := by
  obtain ⟨K,hK,rate⟩ := uniform_rate c i hB hJ (show 2 ≤ k by omega)
    (show 1 ≤ N by omega) (show 3 ≤ n by omega)
  obtain ⟨A,hA,price⟩ := w.estimates c B (j := 1) hJ (show 1+1 ≤ k by omega)
    (show 1 ≤ N by omega) (by omega) hn
  refine ⟨K,hK,A,hA,?_⟩
  filter_upwards [uniform_shape c i B hJ hk hN (show 1 ≤ n by omega),self_mem_nhdsWithin]
    with δ shape hd
  refine ⟨hd,?_⟩
  filter_upwards [shape,rate,price,central_sharp c i hB hJ (show 2 ≤ k by omega)
    (show 1 ≤ N by omega) (show 3 ≤ n by omega)] with ε bend slope estimate center
  rintro s rfl hb hr
  let b := s.face hd
  let f := s.chart e
  have geom (z) (hz : z ∈ Icc b.lo b.hi) : (s.onFace hd hr z hz).Shape :=
    bend _ rfl s.face_short hr (s.face_mem hd hz)
  have bound (z) (hz : z ∈ Icc b.lo b.hi) (α : Word) (ha : α.length ≤ 1) :
      ‖PressureWord.jet α (normalized s.ε ∘ PressureWord.state f) (PressureEnergy.event b.start z)‖ ≤ A := by
    rw [s.face_target hd hr z hz]
    exact ((estimate (s.onFace hd hr z hz) rfl hb).2 α ha).1
  have mid (z) (hz : z ∈ Icc b.lo b.hi) (h : z 0 = 0) :
      (49/50)*i.k*s.ε^51 ≤ f.J (PressureEnergy.event b.start z) ∧
      f.J (PressureEnergy.event b.start z) ≤ (51/50)*i.k*s.ε^51 := by
    let p := s.onFace hd hr z hz
    have m := center p rfl h s.face_short
    have d : p.t-p.u = s.ε^50 := sub_sub_cancel _ _
    rw [d,mul_assoc _ s.ε,mul_assoc _ s.ε,← pow_succ'] at m
    rw [s.face_target hd hr z hz]
    exact m
  have low := (mid _ (s.zero_mem hd) rfl).2
  have pos (z) (hz : z ∈ Icc b.lo b.hi) : 0 < f.J (PressureEnergy.event b.start z) := by
    rw [s.face_target hd hr z hz]
    exact (s.onFace hd hr z hz).thickness_pos (by omega)
  refine ⟨s.face_positive hd,⟨⟨?_,?_⟩,rfl,rfl,(min_le pos (s.zero_mem hd)).trans low⟩,
    ⟨⟨fun z hz => bound z hz [] (by decide),fun z hz j => bound z hz [j] le_rfl⟩,
      ?_,0,s.zero_mem hd,low⟩,?_,mid⟩
  · intro z hz
    rw [s.face_target hd hr z hz]
    exact (geom z hz).upper
  · intro z hz
    rw [s.face_target hd hr z hz]
    exact slope (s.onFace hd hr z hz) rfl
  · intro z hz
    rw [s.face_target hd hr z hz]
    exact (geom z hz).floor
  · intro z hz
    rw [s.face_target hd hr z hz]
    exact (geom z hz).curve

end Sample

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.Sample.Window.faces
