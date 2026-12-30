import MHDFourCusp.TiltedRestart27ClockAxes
import MHDFourCusp.GeneralPencilBounds

/-!
# Continuity of the pressure row on the full range of the strip
-/
set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
open Cusp Set Filter Topology FullBoundary
open FullCover (Angles)
open FullSine (X et ea)
open PressureEnergy (Point Space)
open PressureRows (Chart label D db)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (Budget CenteredPencil Source atLabel)
open PressureWord.Top.Joint.Fiber.Roof (attach closedStrip openStrip)
open PressureWord.Top.Joint.Fiber (BranchBounds)
open scoped ContDiff

open PressureWord.Top.Joint.Fiber (pressureArgs)
open PressureWord.Top.Joint.Fiber.Roof (Base place below)
open PressureWord.Top.Joint.Fiber.Lifted (row row_smooth)
open PressureWord (symbol_regular)

set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

theorem small_entry (M : ℝ) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, M*ε < R/2 :=
  ((show ContinuousAt (fun x : ℝ => M*x) 0 by fun_prop).eventually_lt continuousAt_const
    (by simpa using half_pos hR)).filter_mono nhdsWithin_le_nhds

theorem row_continuous_at (M : ℝ) {R H : ℝ} (hR : 0 < R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {e : PressureRows.Eigen} {U : State}, BranchBounds e U R H →
      ∀ q : Q, dist (pressureArgs q) (U,0) ≤ (1+M)*ε →
        ContinuousAt (row (e.scaled ε)) q := by
  filter_upwards [small_entry (1+M) hR] with ε fee e U branch q h
  have ok := branch.spectral _ (Metric.mem_closedBall.mpr
    (h.trans (fee.le.trans (half_le_self hR.le))))
  exact (row_smooth (symbol_regular (b := e.scaled ε) (z := q) ok.domain ok.speed
    (ok.vector.const_smul ε))).continuousAt

end MHDFourCusp.MHD.CartesianEnergy.FiniteLimit
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.small_entry
#print axioms MHDFourCusp.MHD.CartesianEnergy.FiniteLimit.row_continuous_at
