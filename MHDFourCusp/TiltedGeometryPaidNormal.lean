import MHDFourCusp.TiltedGeometryPaidGradient

/-! The time change does not alter the normal derivative. This lets
the geometric terms use the very same pulled spacing estimate as
the spatial pressure rows. -/

set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 1000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart D db)
open Divergence (dt)
open scoped ContDiff

theorem geometry_dJ_of_normal_step (q : Chart) (t : Point →L[ℝ] ℝ)
    (d₀ : Point) (g : Point → ℝ) (x : Point) {H : ℝ}
    (ht : t dt = 1) (hb : t db = 0) (hg : DifferentiableAt ℝ g x)
    (hdt : D dt g x = 0) (hdb : D db g x = 0) (hn : g x ≠ 0)
    (hq : q.Valid (affineClock t d₀ g x)) :
    let F := affineClock t d₀ g
    let p := F x
    |step normalIndex (q.J ∘ F) x| ≤ H * Real.sqrt (q.J p) →
    |Top.dJ q p .a| ≤ Real.sqrt (2*(H^2/2)) * Real.sqrt (q.J p) := by
  intro F p h
  have hj : DifferentiableAt ℝ q.J p := (hq.J_D db).diff
  have hD : Top.dJ q p .a = step normalIndex (q.J ∘ F) x := by
    rw [Top.dJ,PressureEnergy.partial_eq hj]
    exact (PressureRows.entrance_clock_native_gradient t dt db db d₀ g x q.J
      (q.J ∘ F) ht hb hb hg hdt hdb hn hj Filter.EventuallyEq.rfl).2.1
  rw [hD,show 2*(H^2/2) = H^2 by ring,Real.sqrt_sq_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_right (le_abs_self H) (Real.sqrt_nonneg _))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
