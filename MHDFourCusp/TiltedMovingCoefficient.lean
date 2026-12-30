import MHDFourCusp.TiltedMovingBranch

/-!
# The physical pole and the pressure coefficient

Full Cartesian covector including time. Both normalizations are
kept explicit until the signed pressure scale cancels. The genuine
derivative is nonzero as a consequence of true compression.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8400
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Chart Args db)
open Sobolev (pole conormal poleMatrix)
open Collar (fixedEigen)
open scoped ContDiff

def numerator (i : Family) (x : Args) (w : Angles) :=
  1 - ∑ j : Fin 2, groupVelocity (fixedEigen i) x j.succ * w j

def derivative (i : Family) (x : Args) :=
  genuine (fixedEigen i) x (physicalColumn i x)

def covector (i : Family) (x : Args) : Point →L[ℝ] ℝ :=
  Cartesian.longitudinal 2 - homogeneous (fixedEigen i) x.1 (normal x.2) • Cartesian.time 2 -
    x.2 0 • ContinuousLinearMap.proj (sideIndex 0) -
    x.2 1 • ContinuousLinearMap.proj (sideIndex 1)

def residue (i : Family) (x : Args) (w : Angles) : Point →L[ℝ] State :=
  (covector i x).smulRight
    ((-numerator i x w / (length x.2 * derivative i x)) • physicalColumn i x)

variable {q : Chart} {i : Family} {x : Args} {w : Angles} {z v₀ : Q} {ε : ℝ}

theorem covector_apply (i : Family) (x : Args) (h : Point) :
    covector i x h = -homogeneous (fixedEigen i) x.1 (normal x.2) * h none +
      ∑ j, normal x.2 j * h (some j) := by
  rw [Fin.sum_univ_three]
  change h (some 0) - _ * h none - x.2 0*h (some 1) - x.2 1*h (some 2) =
    _ + (1 * h (some 0) + (-x.2 0) * h (some 1) + (-x.2 1) * h (some 2))
  ring

theorem covector_db (i : Family) (x : Args) : covector i x db = 1 := by
  rw [covector_apply]
  simp [Fin.sum_univ_three,db,Divergence.dx,Cartesian.e,Pi.single_apply]

theorem conormal_eq (row : q.e = (fixedEigen i).scaled ε) (z : Q) :
    conormal q z = covector i (pressureArgs z) := by
  rw [conormal,covector,row,wave_normal]
  rfl

theorem pressure_coefficient (reg : (fixedEigen i).Regular x) :
    residue i x 0 db p = -(gamma * x.1 p) / (length x.2 * derivative i x) := by
  rw [residue,ContinuousLinearMap.smulRight_apply,covector_db,one_smul]
  change -numerator i x 0 / (length x.2 * derivative i x) * physicalColumn i x p = _
  rw [column_pressure reg]
  simp [numerator,div_eq_mul_inv,mul_comm]

private theorem quotient {N t ζ m : ℝ} (hN : 0 < N) (ht : t < 0)
    (eq : N*t = ζ*m) : m ≠ 0 ∧ (-t)⁻¹ * ζ = -N/m := by
  have ne : ζ*m ≠ 0 := eq ▸ mul_ne_zero hN.ne' ht.ne
  have hm : m ≠ 0 := right_ne_zero_of_mul ne
  refine ⟨hm,?_⟩
  rw [eq_div_iff hm,mul_assoc,← eq,inv_neg,neg_mul,mul_comm N t,inv_mul_cancel_left₀ ht.ne]

/-- The signed ε in the actual time word cancels exactly. -/
theorem physical_coefficient (row : q.e = (fixedEigen i).scaled ε)
    (hu : z.1 ∈ Ω) (reg : (fixedEigen i).Regular (pressureArgs z))
    (pos : 0 < groupFactor q.e (pressureArgs z) w) (fall : v₀.2.1.1 < 0)
    (law : groupFactor q.e (pressureArgs z) w * v₀.2.1.1 =
      fderiv ℝ q.e.speed (pressureArgs z) (q.e.vector (pressureArgs z),0)) :
    let x := pressureArgs z
    0 < numerator i x w ∧
    numerator i x w * v₀.2.1.1 = amplitude ε i x * (length x.2 * derivative i x) ∧
    derivative i x ≠ 0 ∧ poleMatrix q z v₀ = residue i x w := by
  intro x
  have fac : groupFactor q.e x w = numerator i x w := by
    rw [row]
    exact group_factor reg.speed w
  have num : 0 < numerator i x w := fac ▸ pos
  have col : q.e.vector x = amplitude ε i x • physicalColumn i x := by
    rw [row]
    exact scaled_column ε i hu
  have id : numerator i x w * v₀.2.1.1 = amplitude ε i x * (length x.2 * derivative i x) := by
    rw [← fac,law,derivative,genuine_eq reg.speed,col]
    have eq : ((amplitude ε i x • physicalColumn i x,0) : Args) =
        amplitude ε i x • ((physicalColumn i x,0) : Args) := by
      rw [Prod.smul_mk,smul_zero]
    rw [eq,map_smul,row]
    rfl
  obtain ⟨ne,rate⟩ := quotient num fall id
  refine ⟨num,id,right_ne_zero_of_mul ne,?_⟩
  rw [poleMatrix,conormal_eq row,residue]
  have eq : pole q z v₀ = (-numerator i x w / (length x.2 * derivative i x)) •
      physicalColumn i x := by
    change (-v₀.2.1.1)⁻¹ • q.e.vector x = _
    rw [col,smul_smul,rate]
  rw [eq]

#print axioms covector_apply
#print axioms pressure_coefficient
#print axioms physical_coefficient
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
end
