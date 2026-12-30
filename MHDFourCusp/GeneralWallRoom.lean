import MHDFourCusp.TiltedRestart27Control
import MHDFourCusp.GeneralVectorRoom

/-!
# Projecting the rescaled packed difference at a variable background
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.FixedWall
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureWord (Point jet state Smooth)
open PressureWord.Top.Joint.Fiber (atLabel)
open scoped ContDiff

variable {q q₀ : Chart} {ε κ ρ : ℝ} {z x : Point}

theorem core_room_at {U : State} (fee : ε^5 ≤ min (κ/4) (ρ/2))
    (start : dist (q₀.args z) (U,0) ≤ min (κ/4) (ρ/2))
    (drift : ‖state q x - state q₀ z‖ ≤ ε^5) :
    dist (q.U x) U ≤ ρ ∧ dist (q.U x) U ≤ κ/2 ∧
      ‖fun j => q.K j x‖ ≤ κ/2 := by
  let w := state q x - state q₀ z
  have h : dist (q.args x) (q₀.args z) ≤ ε^5 := by
    rw [dist_eq_norm]
    exact max_le ((norm_fst_le w).trans drift)
      ((norm_snd_le w.2.1).trans ((norm_fst_le w.2).trans ((norm_snd_le w).trans drift)))
  have near := (dist_triangle _ _ _).trans (add_le_add (h.trans fee) start)
  rw [Chart.args,Prod.dist_eq,dist_zero_right] at near
  obtain ⟨state',tilt⟩ := max_le_iff.mp near
  exact ⟨by linarith only [state',min_le_right (κ/4) (ρ/2)],
    by linarith only [state',min_le_left (κ/4) (ρ/2)],
    by linarith only [tilt,min_le_left (κ/4) (ρ/2)]⟩

end MHDFourCusp.MHD.GraphVector.FixedWall
end
#print axioms MHDFourCusp.MHD.GraphVector.FixedWall.core_room_at
