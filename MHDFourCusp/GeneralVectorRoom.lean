import MHDFourCusp.GeneralVectorAttach
import MHDFourCusp.GeneralVectorStep
import MHDFourCusp.GeneralSlab
import MHDFourCusp.TiltedNativeAttachFamily

/-!
# Nested state sets for all-direction graph restart
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}

structure Room (U : State) (W : Set State) (ρ : ℝ) : Prop where
  positive : 0 < ρ
  ambient : W ⊆ Ω
  inside : Metric.ball U (2*ρ) ⊆ W
  zone : Metric.closedBall U (2*ρ) ⊆ General.zone

theorem Room.make {b r : ℝ} (hb : b ∈ General.fields) (hr : 0 < r)
    (hs : General.Slab.Safe r) (press : W ⊆ Ω) (sub : Metric.ball (General.background b) r ⊆ W) :
    Room (General.background b) W (r/2) :=
  ⟨half_pos hr,press,by rwa [mul_div_cancel₀ _ two_ne_zero],
    by rw [mul_div_cancel₀ _ two_ne_zero]; exact hs b hb⟩

theorem Room.nested (h : Room U W ρ) :
    Metric.closedBall U ρ ⊆ Metric.ball U (2*ρ) := by
  intro v hv
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hv).trans_lt
    (by linarith only [h.positive]))

theorem Room.safe (h : Room U W ρ) : Safe (Metric.ball U (2*ρ)) := by
  intro w hw
  have zone := h.zone (Metric.ball_subset_closedBall hw)
  have pos := zone.1.1
  exact ⟨pos,fun j x => (ConeSpeed.symbol_bound j pos x).trans
    (mul_le_mul_of_nonneg_right (zone.2.1 j).le (ConeSpeed.metric_nonneg pos x))⟩

theorem Room.speed (h : Room U W ρ) (datum : Cauchy.Datum) :
    ∀ w ∈ Metric.ball U (2*ρ), ∀ z ∈ (Cauchy.problem W datum).B w, ‖z‖ ≤ 7/4 := by
  have sub : Metric.ball U (2*ρ) ⊆ oblique :=
    fun _ hw => (h.zone (Metric.ball_subset_closedBall hw)).1
  exact fun _ hw _ hz => ConeSpeed.propagation_bound Metric.isOpen_ball sub
    (by norm_num : (1:ℝ) ≤ 7/4) (ConeSpeed.common_bound sub
      (fun _ hy => (h.zone (Metric.ball_subset_closedBall hy)).2.1) datum) hw hz

structure Trace (U : State) (u : Development (Cauchy.problem W datum))
    (ρ E d : ℝ) (R T : Space → ℝ) (g : Datum) : Prop where
  smoothCut : ContDiff ℝ ∞ R
  smoothRoof : ContDiff ℝ ∞ T
  cutPeriods : HeightPeriods R
  roofPeriods : HeightPeriods T
  dataSmooth : ContDiff ℝ ∞ g
  dataPeriods : Periods g
  energy : Bound U (Metric.closedBall U ρ) E R g
  positiveCut : ∀ x, 0 < R x
  cutSlope : ∀ x, slopeSize (grad R x) ≤ 9/16
  roofSlope : ∀ x, slopeSize (grad T x) ≤ 9/16
  roofGap : ∀ x, 0 ≤ T x-R x ∧ T x-R x ≤ d
  edge : TiltedSeam.OldEdge (Cauchy.problem W datum).B u.sol u.dom
    (R ∘ Cartesian.spaceProj 2) (7/4)
  trace : ∀ x, R x < T x → event (R x) x ∈ u.dom ∧ u.sol (event (R x) x) = g x

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.make
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.nested
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.safe
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.speed
