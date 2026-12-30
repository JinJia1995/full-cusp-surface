import MHDFourCusp.TiltedActiveRawComparison
import MHDFourCusp.PressureEigenScale

/-! Put the pressure row in physical units before taking a compact
coefficient bound. This exposes the single inverse amplitude in the
active raw numerator and removes both divided residual slots. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp
open PressureRows (Chart Eigen D db)

def rawFrameData (q : Chart) (p : Point) : PressureRows.Data :=
  ⟨q.U p,q.J p,fun i => q.K i p,0,fun i => q.W i p⟩

def rawNormalWord (q : Chart) (p : Point) : PressureRows.Data :=
  ⟨D db q.U p,D db q.J p,fun i => D db (q.K i) p,0,fun i => D db (q.W i) p⟩

/-- The right eigenvector uses the scaled branch. The left row in the
first term is the fixed, unscaled row. Neither the background data
nor the differentiated data contains V in this formula. -/
def normalizedRawRate (q : Chart) (e : Eigen) (ε : ℝ) (p : Point) : ℝ :=
  let f := (e.scaled ε).frame (rawFrameData q p)
  let a := rawNormalWord q p
  let Z := D db q.U p - f.R;
  -(e.ℓ (f.M' a Z + f.M (D db (D db q.U) p - f.R' a) +
    (a.J • f.div f.W + q.J p • (f.change a.U + f.div a.W)))) - ε * f.ΛU Z

theorem raw_rate_physical_units (q : Chart) (e : Eigen) (ε : ℝ) (p : Point)
    (h : q.Valid p) (he : ε ≠ 0) (hb : q.e = e.scaled ε) :
    ε * rawRateNumerator q p = normalizedRawRate q e ε p := by
  let f := q.frame p
  let a := q.jet db p
  let Z := rawNormalError q p
  let H := f.M' a Z + f.M (D db (D db q.U) p - f.R' a) +
    (a.J • f.div f.W + q.J p • (f.change a.U + f.div a.W))
  have hrow : ε * f.ℓ H = e.ℓ H := by
    change ε * q.e.ℓ H = e.ℓ H
    rw [hb]
    change ε * (ε⁻¹ * e.ℓ H) = _
    rw [← mul_assoc,mul_inv_cancel₀ he,one_mul]
  have hx : rawRateNumerator q p = -(f.ℓ H) - f.ΛU Z :=
    rawRateNumerator_formula q p h
  rw [hx,mul_sub,mul_neg,hrow]
  unfold normalizedRawRate
  dsimp only
  congr 1 <;> rw [← hb] <;> rfl

end MHDFourCusp.MHD.PressureWord.Top
#print axioms MHDFourCusp.MHD.PressureWord.Top.raw_rate_physical_units
