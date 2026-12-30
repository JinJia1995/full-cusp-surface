import MHDFourCusp.GeneralEntranceSites
import MHDFourCusp.TiltedCollarSpectrum
import MHDFourCusp.TiltedMovingShort

/-!
# Uniform wave and matrix bounds on a spectral ball
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}
open MHDFourCusp.Terminal.EntranceCell (Spectral)
open PressureRows (Args)
variable {U : State} {e : Eigen} {H L : ℝ}

structure BranchBounds (e : Eigen) (U : State) (r H : ℝ) : Prop where
  radius : 0 < r
  cost : 0 < H
  row : ‖e.ℓ‖ ≤ H
  spectral : ∀ x ∈ Metric.closedBall (U,0) r, Spectral e x
  speed : ∀ x ∈ Metric.closedBall (U,0) r, |e.speed x| ≤ H
  vector : ∀ x ∈ Metric.closedBall (U,0) r, ‖e.vector x‖ ≤ H
  pencil : ∀ x ∈ Metric.closedBall (U,0) r, ‖e.M x‖ ≤ H
  transverse : ∀ j : Axis, ∀ x ∈ Metric.closedBall (U,(0 : PressureRows.Slopes)) r,
    ‖MHD.transverse j x.1‖ ≤ H
  lip : ∀ x ∈ Metric.closedBall (U,0) r, ∀ y ∈ Metric.closedBall (U,0) r,
    ‖e.vector x - e.vector y‖ ≤ H * dist x y

theorem rate_row (e : Eigen) (he : 0 < ε) : ‖(e.scaled ε).ℓ‖ ≤ ‖e.ℓ‖ / ε := by
  refine (norm_smul_le ε⁻¹ e.ℓ).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),div_eq_mul_inv,mul_comm]

theorem BranchBounds.scale (h : BranchBounds e U r H) (hd : L ∈ Icc 1 2) :
    BranchBounds (e.scaled L) U r (2*H) := by
  have hl := zero_lt_one.trans_le hd.1
  have up : H ≤ 2*H := le_mul_of_one_le_left h.cost.le (by norm_num)
  refine ⟨h.radius,mul_pos two_pos h.cost,(rate_row e hl).trans
    ((div_le_self (norm_nonneg _) hd.1).trans (h.row.trans up)),
    fun _ hx => (h.spectral _ hx).scale hl,fun _ hx => (h.speed _ hx).trans up,?_,
    fun _ hx => (h.pencil _ hx).trans up,fun j _ hx => (h.transverse j _ hx).trans up,?_⟩
  · intro x hx
    change ‖L • e.vector x‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hl]
    exact mul_le_mul hd.2 (h.vector x hx) (norm_nonneg _) zero_le_two
  · intro x hx y hy
    change ‖L • e.vector x - L • e.vector y‖ ≤ _
    rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hl,mul_assoc]
    exact mul_le_mul hd.2 (h.lip x hx y hy) (norm_nonneg _) zero_le_two

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.rate_row
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.BranchBounds.scale
