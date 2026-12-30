import MHDFourCusp.TiltedCollarSpectrum

/-!
# First-order entrance tests from the measured state

The only time derivative of the graph is eliminated by the value
equation. Its pressure row costs ε⁻¹, so a *linear* residual bound is
enough here. In particular the already available quadratic residual
does not have to be differentiated for this test.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open PressureRows (Chart Axis D db dy)
open Divergence (dt)
open scoped ContDiff

variable {q : Chart} {z : Point} {i : Family} {κ H A ε S : ℝ}

/-- All four measured entries are ordinary zero-order chart variables. -/
structure EntrySize (q : Chart) (z : Point) (A ε : ℝ) : Prop where
  cap : q.J z ≤ 1
  state : ‖q.U z-MHD.rest‖ ≤ A*ε
  slope : ‖fun j => q.K j z‖ ≤ A*ε
  residual : ‖(PressureWord.state q z).2.2‖ ≤ A*ε

theorem EntrySize.of_quadratic (he : ε ∈ Ioc (0:ℝ) 1) (hA : 0 ≤ A)
    (cap : q.J z ≤ 1) (state : ‖q.U z-MHD.rest‖ ≤ A*ε)
    (slope : ‖fun j => q.K j z‖ ≤ A*ε) (residual : ‖(PressureWord.state q z).2.2‖ ≤ A*ε^2) :
    EntrySize q z A ε := by
  refine ⟨cap,state,slope,residual.trans (mul_le_mul_of_nonneg_left ?_ hA)⟩
  simpa only [pow_one] using pow_le_pow_of_le_one he.1.le he.2 (by decide : 1 ≤ 2)

theorem args_le (state : ‖q.U z-MHD.rest‖ ≤ S) (slope : ‖fun j => q.K j z‖ ≤ S) :
    dist (q.args z) (MHD.rest,0) ≤ S := by
  rw [Prod.dist_eq,max_le_iff,dist_eq_norm,dist_zero_right]
  exact ⟨state,slope⟩

/-- A separate short route when the entrance provides the physical
speed correction directly instead of the packed residual. -/
theorem Spectrum.first_of_shift (s : Spectrum κ H) (row : q.e = (fixedEigen i).scaled ε)
    (valid : q.Valid z) (cap : q.J z ≤ 1) (room : dist (q.args z) (MHD.rest,0) ≤ κ/2)
    (shift : |q.J z*(q.frame z).σ| ≤ S) :
    ∀ j : Index, |D (Cartesian.e j) q.Φ z| ≤ 1+H+S := by
  have hs : 0 ≤ S := (abs_nonneg _).trans shift
  have room₁ : 1 ≤ 1+H+S := (le_add_of_nonneg_right s.cost.le).trans (le_add_of_nonneg_right hs)
  have time : |D dt q.Φ z| ≤ 1+H+S := by
    have mem : q.args z ∈ spectralBall κ :=
      s.contains (Metric.mem_closedBall.mpr (room.trans (half_le_self s.pos.le)))
    have speed : |q.e.speed (q.args z)| ≤ H := by
      rw [row,PressureRows.Eigen.scaled]
      exact s.speed i _ mem
    rw [valid.base.values.1]
    change |q.e.speed (q.args z)-q.J z*(q.frame z).σ| ≤ _
    exact (abs_sub _ _).trans (add_le_add (speed.trans (le_add_of_nonneg_left zero_le_one)) shift)
  have space (j : Axis) : |q.K j z| ≤ 1+H+S := by
    have hK : ‖fun j => q.K j z‖ ≤ κ/2 := by
      rw [Prod.dist_eq,max_le_iff,dist_zero_right] at room
      exact room.2
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (fun j => q.K j z) j).trans
      (hK.trans ((half_le_self s.pos.le).trans (s.small.trans room₁)))
  intro j
  cases j with
  | none => exact time
  | some j =>
    cases j using Fin.cases with
    | zero =>
      change |q.J z| ≤ _
      rw [abs_of_pos valid.positive]
      exact cap.trans room₁
    | succ j => exact space j

/-- The norm estimate is on the original physical frame. The factor of
ε from the residual is cancelled against the scaled pressure row once. -/
private theorem frame_shift (p : PressureRows.Frame) (he : 0 < ε)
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

private theorem frame_M (e : PressureRows.Eigen) (p : PressureRows.Data) :
    (e.frame p).M = e.M (p.U,p.K) := rfl

private theorem scaled_M (e : PressureRows.Eigen) (ε : ℝ) (w : PressureRows.Args) :
    (e.scaled ε).M w = e.M w := rfl

theorem Spectrum.shift_of_residual (s : Spectrum κ H) (he : 0 < ε)
    (row : q.e = (fixedEigen i).scaled ε) (valid : q.Valid z) (cap : q.J z ≤ 1)
    (mem : q.args z ∈ spectralBall κ) (residual : ‖(state q z).2.2‖ ≤ A*ε) :
    |q.J z*(q.frame z).σ| ≤ 3*H^2*A := by
  rw [abs_mul,abs_of_pos valid.positive]
  refine (mul_le_of_le_one_left (abs_nonneg _) cap).trans ?_
  have pencil_eq : (q.frame z).M = (fixedEigen i).M (q.args z) :=
    (frame_M q.e (q.data z)).trans
      ((congrArg (fun e : PressureRows.Eigen => e.M (q.args z)) row).trans
        (scaled_M (fixedEigen i) ε (q.args z)))
  have pencil_bound : ‖(q.frame z).M‖ ≤ H :=
    (congrArg (fun b : PressureRows.Mat => ‖b‖) pencil_eq).trans_le
      (s.pencil i (q.args z) mem)
  have side_bound (j : Axis) : ‖(q.frame z).D j‖ ≤ H :=
    s.transverse j (q.args z) mem
  have res : ‖((q.frame z).V,(q.frame z).W)‖ ≤ A*ε := residual
  have V : ‖(q.frame z).V‖ ≤ A*ε :=
    (norm_fst_le ((q.frame z).V,(q.frame z).W)).trans res
  have W : ‖(q.frame z).W‖ ≤ A*ε :=
    (norm_snd_le ((q.frame z).V,(q.frame z).W)).trans res
  have ℓ : ‖q.e.ℓ‖ ≤ H/ε :=
    (congrArg (fun e : PressureRows.Eigen => ‖e.ℓ‖) row).trans_le
      ((fixed_row_norm i he).trans_le (div_le_div_of_nonneg_right (s.row i) he.le))
  exact frame_shift (q.frame z) he s.cost pencil_bound side_bound V
    (fun j => (norm_le_pi_norm (q.frame z).W j).trans W) ℓ

def entranceCost (H A : ℝ) := 1+H+3*H^2*A

theorem Spectrum.entry (s : Spectrum κ H) (he : 0 < ε) (small : A*ε ≤ κ/2)
    (row : q.e = (fixedEigen i).scaled ε) (valid : q.Valid z) (size : EntrySize q z A ε) :
    dist (q.args z) (MHD.rest,0) ≤ κ/2 ∧
    ∀ j : Index, |D (Cartesian.e j) q.Φ z| ≤ entranceCost H A := by
  have room := (args_le size.state size.slope).trans small
  have mem := s.contains (Metric.mem_closedBall.mpr (room.trans (half_le_self s.pos.le)))
  exact ⟨room,s.first_of_shift row valid size.cap room
    (s.shift_of_residual he row valid size.cap mem size.residual)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Spectrum.first_of_shift
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Spectrum.entry
