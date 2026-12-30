import MHDFourCusp.TiltedMovingCoefficient
import MHDFourCusp.GeneralWaveColumn

/-!
# Exact residue and cancellation for an arbitrary signed pressure scale
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Chart Args db)
open Sobolev (pole conormal poleMatrix)


open scoped ContDiff
open PressureRows (Eigen)

def numerator (e₀ : Eigen) (x : Args) (w : Angles) :=
  1 - ∑ j : Fin 2, groupVelocity e₀ x j.succ * w j

def derivative (e₀ : Eigen) (d₀ : ℝ) (x : Args) :=
  genuine e₀ x (physicalColumn e₀ d₀ x)

def covector (e₀ : Eigen) (x : Args) : Point →L[ℝ] ℝ :=
  Cartesian.longitudinal 2 - homogeneous e₀ x.1 (normal x.2) • Cartesian.time 2 -
    x.2 0 • ContinuousLinearMap.proj (sideIndex 0) -
    x.2 1 • ContinuousLinearMap.proj (sideIndex 1)

def residue (e₀ : Eigen) (d₀ : ℝ) (x : Args) (w : Angles) : Point →L[ℝ] State :=
  (covector e₀ x).smulRight
    ((-numerator e₀ x w / (length x.2 * derivative e₀ d₀ x)) • physicalColumn e₀ d₀ x)

variable {q : Chart} {e₀ : Eigen} {d₀ : ℝ} {x : Args} {w : Angles} {z v₀ : Q} {ε : ℝ}

theorem covector_apply (e₀ : Eigen) (x : Args) (h : Point) :
    covector e₀ x h = -homogeneous e₀ x.1 (normal x.2) * h none +
      ∑ j, normal x.2 j * h (some j) := by
  rw [Fin.sum_univ_three]
  change h (some 0) - _ * h none - x.2 0*h (some 1) - x.2 1*h (some 2) =
    _ + (1 * h (some 0) + (-x.2 0) * h (some 1) + (-x.2 1) * h (some 2))
  ring

theorem covector_db (e₀ : Eigen) (x : Args) : covector e₀ x db = 1 := by
  rw [covector_apply]
  simp [Fin.sum_univ_three,db,Divergence.dx,Cartesian.e,Pi.single_apply]

theorem conormal_eq (row : q.e = e₀.scaled ε) (z : Q) :
    conormal q z = covector e₀ (pressureArgs z) := by
  rw [conormal,covector,row,wave_normal]
  rfl

theorem pressure_coefficient (hrow : e₀.ℓ = Pressure.row d₀) (reg : e₀.Regular x) :
    residue e₀ d₀ x 0 db p = -(gamma * x.1 p) / (length x.2 * derivative e₀ d₀ x) := by
  rw [residue,ContinuousLinearMap.smulRight_apply,covector_db,one_smul]
  change -numerator e₀ x 0 / (length x.2 * derivative e₀ d₀ x) * physicalColumn e₀ d₀ x p = _
  rw [column_pressure hrow reg]
  simp [numerator,div_eq_mul_inv,mul_comm]

private theorem quotient {N t ζ m : ℝ} (hN : 0 < N) (ht : t < 0)
    (eq : N*t = ζ*m) : m ≠ 0 ∧ (-t)⁻¹ * ζ = -N/m := by
  have ne : ζ*m ≠ 0 := eq ▸ mul_ne_zero hN.ne' ht.ne
  have hm : m ≠ 0 := right_ne_zero_of_mul ne
  refine ⟨hm,?_⟩
  rw [eq_div_iff hm,mul_assoc,← eq,inv_neg,neg_mul,mul_comm N t,inv_mul_cancel_left₀ ht.ne]

/-- The signed ε in the actual time word cancels exactly. -/
theorem physical_coefficient (hd₀ : d₀ ≠ 0) (row : q.e = e₀.scaled ε)
    (hu : z.1 ∈ Ω) (reg : e₀.Regular (pressureArgs z))
    (pos : 0 < groupFactor q.e (pressureArgs z) w) (fall : v₀.2.1.1 < 0)
    (law : groupFactor q.e (pressureArgs z) w * v₀.2.1.1 =
      fderiv ℝ q.e.speed (pressureArgs z) (q.e.vector (pressureArgs z),0)) :
    let x := pressureArgs z
    0 < numerator e₀ x w ∧
    numerator e₀ x w * v₀.2.1.1 = amplitude ε d₀ x * (length x.2 * derivative e₀ d₀ x) ∧
    derivative e₀ d₀ x ≠ 0 ∧ poleMatrix q z v₀ = residue e₀ d₀ x w := by
  intro x
  have fac : groupFactor q.e x w = numerator e₀ x w := by
    rw [row]
    exact group_factor reg.speed w
  have num : 0 < numerator e₀ x w := fac ▸ pos
  have col : q.e.vector x = amplitude ε d₀ x • physicalColumn e₀ d₀ x := by
    rw [row]
    exact scaled_column ε e₀ hd₀ hu
  have id : numerator e₀ x w * v₀.2.1.1 = amplitude ε d₀ x * (length x.2 * derivative e₀ d₀ x) := by
    rw [← fac,law,derivative,genuine_eq reg.speed,col]
    have eq : ((amplitude ε d₀ x • physicalColumn e₀ d₀ x,0) : Args) =
        amplitude ε d₀ x • ((physicalColumn e₀ d₀ x,0) : Args) := by
      rw [Prod.smul_mk,smul_zero]
    rw [eq,map_smul,row]
    rfl
  obtain ⟨ne,rate⟩ := quotient num fall id
  refine ⟨num,id,right_ne_zero_of_mul ne,?_⟩
  rw [poleMatrix,conormal_eq row,residue]
  have eq : pole q z v₀ = (-numerator e₀ x w / (length x.2 * derivative e₀ d₀ x)) •
      physicalColumn e₀ d₀ x := by
    change (-v₀.2.1.1)⁻¹ • q.e.vector x = _
    rw [col,smul_smul,rate]
  rw [eq]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.covector_apply
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.covector_db
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.conormal_eq
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.pressure_coefficient
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.physical_coefficient
