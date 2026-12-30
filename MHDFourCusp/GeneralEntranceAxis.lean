import MHDFourCusp.GeneralEntranceAlgebra
import MHDFourCusp.LocalPressure
import MHDFourCusp.EntranceGluing

/-!
# A change of the physical longitudinal coordinate with fixed time and angles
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
open Cusp.FullAtlas (event)
open PressureRows (db)
variable {N : ℕ}

def changeAxis (φ : Point → ℝ) (y : Point) : Point :=
  y + (φ y-PressureRows.label y) • db

theorem change_event (φ : Point → ℝ) (u l : ℝ) (θ : FullCover.Angles) :
    changeAxis φ (event u l θ) = event u (φ (event u l θ)) θ := by
  rw [changeAxis,PressureRows.label,FullAtlas.long_event]
  unfold event db Divergence.dx
  module

theorem change_coordinates (φ : Point → ℝ) (y : Point) :
    changeAxis φ y = event (Cartesian.time 2 y) (φ y) (FullAtlas.transverse y) := by
  simpa only [FullAtlas.event_coordinates] using change_event φ (Cartesian.time 2 y)
    (Cartesian.longitudinal 2 y) (FullAtlas.transverse y)

theorem change_smooth {φ : Point → ℝ} {y : Point} (h : ContDiffAt ℝ ∞ φ y) :
    ContDiffAt ℝ ∞ (changeAxis φ) y :=
  contDiffAt_id.add ((h.sub PressureRows.label.contDiff.contDiffAt).smul contDiffAt_const)

theorem change_diff {φ : Point → ℝ} {y : Point} (h : DifferentiableAt ℝ φ y)
    (v : Point) :
    fderiv ℝ (changeAxis φ) y v = v + (fderiv ℝ φ y v-PressureRows.label v) • db := by
  have hh := (hasFDerivAt_id (𝕜 := ℝ) y).add
    ((h.hasFDerivAt.sub PressureRows.label.hasFDerivAt).smul_const db)
  simpa only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply,ContinuousLinearMap.smulRight_apply] using
    DFunLike.congr_fun hh.fderiv v

theorem change_positive {S : Type} {p : S → Point} {φ : S → Point → ℝ}
    (h : ∀ s, ∀ᶠ y in 𝓝 (p s), ContDiffAt ℝ ∞ (φ s) y)
    (d : ∀ j : Index, SmoothJetBound p N (fun s => step j (φ s))) :
    PositiveJetBound p (N+1) (fun s => changeAxis (φ s)) := by
  refine positive (fun s => change_smooth (h s).self_of_nhds) ?_
  intro j
  have b : SmoothJetBound p N (fun s y => Cartesian.e j +
      (step j (φ s) y-PressureRows.label (Cartesian.e j)) • db) :=
    (SmoothJetBound.const _).add (((d j).sub (SmoothJetBound.const _)).smul (SmoothJetBound.const _))
  apply b.germ
  intro s
  exact (h s).mono fun _ hv => change_diff (hv.differentiableAt (by simp)) _

end MHDFourCusp.MHD.General.Entry
end
#print axioms MHDFourCusp.MHD.General.Entry.change_event
#print axioms MHDFourCusp.MHD.General.Entry.change_coordinates
#print axioms MHDFourCusp.MHD.General.Entry.change_smooth
#print axioms MHDFourCusp.MHD.General.Entry.change_diff
#print axioms MHDFourCusp.MHD.General.Entry.change_positive
