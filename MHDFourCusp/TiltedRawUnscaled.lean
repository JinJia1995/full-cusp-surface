import MHDFourCusp.TiltedRawAmplitude

/-! Remove the inverse amplitude from the coefficient functions,
including the eigenvector derivatives in the raw normal numerator. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart Eigen D db)

theorem scaled_raw_eigen_deriv (e : Eigen) (ε : ℝ)
    (d w : PressureRows.Data) (h : DifferentiableAt ℝ e.vector (d.U,d.K)) :
    ((e.scaled ε).frame d).R' w = ε • (e.frame d).R' w := by
  unfold PressureRows.Frame.R' PressureRows.Frame.turn PressureRows.Eigen.frame
    PressureRows.Eigen.scaled PressureRows.D
  dsimp only
  simp only [fderiv_const_smul h, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    smul_add, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_comm (w.K i) ε]

/-- In this formula every coefficient uses the unscaled eigen-system.
The amplitude only multiplies the right eigenvector, its derivative,
and the final (\Lambda_U) term. -/
def unscaledRawRate (q : Chart) (e : Eigen) (ε : ℝ) (p : Point) : ℝ :=
  let f := e.frame (rawFrameData q p)
  let a := rawNormalWord q p
  let Z := D db q.U p - ε • f.R;
  -(e.ℓ (f.M' a Z + f.M (D db (D db q.U) p - ε • f.R' a) +
    (a.J • f.div f.W + q.J p • (f.change a.U + f.div a.W)))) - ε * f.ΛU Z

theorem raw_rate_unscaled_eigen (q : Chart) (e : Eigen) (ε : ℝ) (p : Point)
    (h : q.Valid p) (he : ε ≠ 0) (hb : q.e = e.scaled ε)
    (hR : DifferentiableAt ℝ e.vector (q.args p)) :
    ε * rawRateNumerator q p = unscaledRawRate q e ε p := by
  rw [raw_rate_physical_units q e ε p h he hb]
  unfold normalizedRawRate unscaledRawRate
  dsimp only
  rw [scaled_raw_eigen_deriv e ε (rawFrameData q p) (rawNormalWord q p) hR]
  rfl

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_unscaled_eigen
