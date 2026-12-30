import MHDFourCusp.GeneralPencilCompact
import MHDFourCusp.TiltedCollarEntrance

/-!
# A uniform bound for the longitudinal speed in the physical frame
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
open Divergence (dt)
open PressureRows (D)
variable {z : Point}

private theorem frame_cost (p : PressureRows.Frame) (he : 0 < ε)
    (hH : 0 < H) (hM : ‖p.M‖ ≤ H) (hT : ∀ j, ‖p.D j‖ ≤ H)
    (hV : ‖p.V‖ ≤ A*ε) (hW : ∀ j, ‖p.W j‖ ≤ A*ε) (hrow : ‖p.ℓ‖ ≤ H/ε) :
    |p.σ| ≤ 3*H^2*A := by
  have mv : ‖p.M p.V‖ ≤ H*(A*ε) :=
    (p.M.le_opNorm _).trans (mul_le_mul hM hV (norm_nonneg _) hH.le)
  have tw (j : Axis) : ‖p.D j (p.W j)‖ ≤ H*(A*ε) :=
    ((p.D j).le_opNorm _).trans (mul_le_mul (hT j) (hW j) (norm_nonneg _) hH.le)
  have div : ‖p.div p.W‖ ≤ H*(A*ε) + H*(A*ε) := by
    rw [PressureRows.Frame.div,Fin.sum_univ_two]
    exact (norm_add_le _ _).trans (add_le_add (tw 0) (tw 1))
  have g : ‖p.G‖ ≤ 3*H*(A*ε) := by
    rw [PressureRows.Frame.G]
    exact (norm_add_le _ _).trans ((add_le_add mv div).trans_eq (by ring))
  rw [PressureRows.Frame.σ,abs_neg,← Real.norm_eq_abs]
  have scale : (H/ε)*(3*H*(A*ε)) = 3*H^2*A := by
    field_simp
    ring
  exact (p.ℓ.le_opNorm _).trans
    ((mul_le_mul hrow g (norm_nonneg _) (div_nonneg hH.le he.le)).trans_eq scale)

private theorem frame_M_eq (e : PressureRows.Eigen) (p : PressureRows.Data) :
    (e.frame p).M = e.M (p.U,p.K) := rfl

private theorem scaled_M_eq (e : PressureRows.Eigen) (ε : ℝ) (w : PressureRows.Args) :
    (e.scaled ε).M w = e.M w := rfl

theorem BranchBounds.time_cost (s : BranchBounds e U r H) (he : 0 < ε)
    (row : q.e = e.scaled ε) (valid : q.Valid z) (cap : q.J z ≤ 1)
    (mem : q.args z ∈ Metric.closedBall (U,0) r) (residual : ‖(state q z).2.2‖ ≤ A*ε) :
    |D dt q.Φ z| ≤ Collar.entranceCost H A := by
  rw [valid.base.values.1]
  change |q.e.speed (q.args z)-q.J z*(q.frame z).σ| ≤ _
  apply (abs_sub _ _).trans
  apply add_le_add
  · rw [row]
    exact (s.speed _ mem).trans (le_add_of_nonneg_left zero_le_one)
  rw [abs_mul,abs_of_pos valid.positive]
  refine (mul_le_of_le_one_left (abs_nonneg _) cap).trans ?_
  have pencil_eq : (q.frame z).M = e.M (q.args z) :=
    (frame_M_eq q.e (q.data z)).trans
      ((congrArg (fun e : PressureRows.Eigen => e.M (q.args z)) row).trans
        (scaled_M_eq e ε (q.args z)))
  have pencil_bound : ‖(q.frame z).M‖ ≤ H :=
    (congrArg (fun b : PressureRows.Mat => ‖b‖) pencil_eq).trans_le
      (s.pencil (q.args z) mem)
  have side_bound (j : Axis) : ‖(q.frame z).D j‖ ≤ H :=
    s.transverse j (q.args z) mem
  have res : ‖((q.frame z).V,(q.frame z).W)‖ ≤ A*ε := residual
  have V : ‖(q.frame z).V‖ ≤ A*ε :=
    (norm_fst_le ((q.frame z).V,(q.frame z).W)).trans res
  have W : ‖(q.frame z).W‖ ≤ A*ε :=
    (norm_snd_le ((q.frame z).V,(q.frame z).W)).trans res
  have ℓ : ‖q.e.ℓ‖ ≤ H/ε :=
    (congrArg (fun e : PressureRows.Eigen => ‖e.ℓ‖) row).trans_le
      ((rate_row e he).trans (div_le_div_of_nonneg_right s.row he.le))
  exact frame_cost (q.frame z) he s.cost pencil_bound side_bound V
    (fun j => (norm_le_pi_norm (q.frame z).W j).trans W) ℓ

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.BranchBounds.time_cost
