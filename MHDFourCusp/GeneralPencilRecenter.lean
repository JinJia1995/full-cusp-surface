import MHDFourCusp.GeneralPencilMeasured

/-!
# A common spectral disk centered at the actual magnetic background
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Eigen)
open General (background)
variable {i : Family} {ε : ℝ} {T : Angles → ℝ} {Y : Angles → Point}

theorem BranchBounds.centered {e : Eigen} {U V : State} {r H : ℝ}
    (s : BranchBounds e U r H) (h : dist V U ≤ r/4+r/2) :
    BranchBounds e V (r/4) H := by
  have sub : Metric.closedBall (V,(0:PressureRows.Slopes)) (r/4) ⊆ Metric.closedBall (U,0) r := by
    intro x hx
    have d : dist (V,(0:PressureRows.Slopes)) (U,0) ≤ r/4+r/2 := by
      simpa only [Prod.dist_eq,dist_self,max_eq_left dist_nonneg] using h
    exact Metric.mem_closedBall.mpr ((dist_triangle _ (V,0) _).trans
      (by linarith only [Metric.mem_closedBall.mp hx,d]))
  exact ⟨div_pos s.radius (by norm_num),s.cost,s.row,fun x hx => s.spectral x (sub hx),
    fun x hx => s.speed x (sub hx),fun x hx => s.vector x (sub hx),
    fun x hx => s.pencil x (sub hx),fun j x hx => s.transverse j x (sub hx),
    fun x hx y hy => s.lip x (sub hx) y (sub hy)⟩

theorem MeasuredPencil.branch_at {P : Problem 2 State} {v : Development P} {d : PencilBounds}
    {e : Eigen} {β τ x D : ℝ} {m : ℕ} (a : MeasuredPencil v i d e β ε τ x m D T Y)
    (tiny : d.M*ε ≤ d.r/4) :
    BranchBounds e (background β) (d.r/4) d.H := by
  let y := a.pencil.center 0
  let z := a.q.args (atLabel (τ-ε^50) y)
  apply a.branch.centered
  have l : dist (background β) z.1 ≤ d.r/4 := by
    rw [dist_comm]
    exact (show dist z.1 (background β) ≤ dist z (background β,0) from le_max_left _ _).trans
      ((a.close y).trans tiny)
  have r : dist z.1 d.U ≤ d.r/2 :=
    (show dist z.1 d.U ≤ dist z (d.U,0) from le_max_left _ _).trans (a.entry y)
  exact (dist_triangle _ z.1 _).trans (add_le_add l r)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.BranchBounds.centered
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.MeasuredPencil.branch_at
