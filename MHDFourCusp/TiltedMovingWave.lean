import MHDFourCusp.TiltedMovingIdentity

/-!
# The oriented normal, group velocity and genuine derivative

The actual MHD symbol is assembled in Cartesian coordinates. The
positive first component of the normal fixes a smooth homogeneous
extension near both the graph normal and its unit direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
open Cusp Set Filter Topology
open FullCover (Angles)
open PressureRows (Eigen Args)
open Collar (fixedEigen)
open scoped ContDiff

abbrev Vector := Fin 3 → ℝ
def normal (K : Angles) : Vector := Fin.cases 1 (-K)
def length (K : Angles) := Real.sqrt (1 + (K 0)^2 + (K 1)^2)
def unit (K : Angles) : Vector := (length K)⁻¹ • normal K
def side : Vector →L[ℝ] Angles :=
  ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
def slope (n : Vector) : Angles := (-(n 0)⁻¹) • side n
def symbol (U : State) (n : Vector) :=
  ∑ j, n j • MHD.symbol j U
def homogeneous (e : Eigen) (U : State) (n : Vector) :=
  n 0 * e.speed (U,slope n)
def groupVelocity (e : Eigen) (x : Args) : Vector :=
  fun j => fderiv ℝ (homogeneous e x.1) (normal x.2) (Pi.single j 1)
def genuine (e : Eigen) (x : Args) (r : State) :=
  fderiv ℝ (fun U => homogeneous e U (unit x.2)) x.1 r

variable {e : Eigen} {U : State} {K : Angles} {x : Args} {n : Vector}

theorem length_pos (K : Angles) : 0 < length K := by unfold length; positivity

@[simp] theorem normal_zero (K : Angles) : normal K 0 = 1 := rfl
@[simp] theorem normal_succ (K : Angles) (j : Fin 2) : normal K j.succ = -K j := rfl
@[simp] theorem side_normal (K : Angles) : side (normal K) = -K := rfl
@[simp] theorem slope_normal (K : Angles) : slope (normal K) = K := by simp [slope]

@[simp] theorem unit_zero (K : Angles) : unit K 0 = (length K)⁻¹ := by simp [unit]

@[simp] theorem slope_unit (K : Angles) : slope (unit K) = K := by
  rw [slope,unit_zero,unit,map_smul,side_normal,inv_inv,smul_smul,neg_mul,
    mul_inv_cancel₀ (length_pos K).ne']
  simp

theorem unit_length (K : Angles) : ∑ j, (unit K j)^2 = 1 := by
  have pos := (length_pos K).ne'
  have sq : (length K)^2 = 1 + (K 0)^2 + (K 1)^2 := Real.sq_sqrt (by positivity)
  rw [Fin.sum_univ_three]
  change (unit K 0)^2 + ((length K)⁻¹ * -(K 0))^2 + ((length K)⁻¹ * -(K 1))^2 = 1
  rw [unit_zero]
  field_simp
  linarith only [sq]

theorem symbol_eq (U : State) (hn : n 0 ≠ 0) :
    symbol U n = n 0 • PressureRows.pencil (U,slope n) := by
  change ∑ j, n j • MHD.symbol j U =
    n 0 • (longitudinal U - ∑ j, slope n j • transverse j U)
  rw [Fin.sum_univ_three,Fin.sum_univ_two,smul_sub,smul_add,smul_smul,smul_smul]
  have aux (j : Fin 2) : n 0 * slope n j = -n j.succ := by
    change n 0 * (-(n 0)⁻¹ * n j.succ) = -n j.succ
    field_simp
    ring
  rw [aux,aux]
  apply ContinuousLinearMap.ext
  intro y
  apply PiLp.ext
  intro j
  change n 0 * MHD.symbol 0 U y j + n 1 * MHD.symbol 1 U y j + n 2 * MHD.symbol 2 U y j =
    n 0 * MHD.symbol 0 U y j - ((-n 1) * MHD.symbol 1 U y j + (-n 2) * MHD.symbol 2 U y j)
  ring

theorem homogeneous_eigen (hn : n 0 ≠ 0) (reg : e.Regular (U,slope n)) :
    symbol U n (e.vector (U,slope n)) =
      homogeneous e U n • e.vector (U,slope n) := by
  have h := reg.eigen.self_of_nhds
  rw [Eigen.M,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply,sub_eq_zero] at h
  rw [symbol_eq U hn,ContinuousLinearMap.smul_apply,h,smul_smul]
  rfl

theorem ray (t : ℝ) (ht : t ≠ 0) (e : Eigen) (U : State) (n : Vector) :
    homogeneous e U (t • n) = t * homogeneous e U n := by
  have eq : slope (t • n) = slope n := by
    rw [slope,slope,map_smul,smul_smul,Pi.smul_apply,smul_eq_mul,mul_inv_rev,neg_mul,
      mul_assoc,inv_mul_cancel₀ ht,mul_one]
  rw [homogeneous,eq,homogeneous,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem wave_normal (e : Eigen) (U : State) (K : Angles) :
    homogeneous e U (normal K) = e.speed (U,K) := by simp [homogeneous]

theorem genuine_eq (h : DifferentiableAt ℝ e.speed x) (r : State) :
    length x.2 * genuine e x r = fderiv ℝ e.speed x (r,0) := by
  let f := fun U : State => (U,x.2)
  have d : HasFDerivAt f (ContinuousLinearMap.inl ℝ State Angles) x.1 :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  have g := (h.hasFDerivAt.comp x.1 d).const_mul (length x.2)⁻¹
  have eq : (fun U => homogeneous e U (unit x.2)) =
      fun U => (length x.2)⁻¹ * (e.speed ∘ f) U := by
    funext U
    rw [homogeneous,slope_unit,unit_zero]
    rfl
  rw [genuine,eq,g.fderiv]
  change length x.2 * ((length x.2)⁻¹ * fderiv ℝ e.speed x (r,0)) = _
  rw [mul_inv_cancel_left₀ (length_pos _).ne']

theorem speed_diff (h : DifferentiableAt ℝ e.speed x) :
    DifferentiableAt ℝ (homogeneous e x.1) (normal x.2) := by
  have hn : DifferentiableAt ℝ (fun n : Vector => n 0) (normal x.2) :=
    (ContinuousLinearMap.proj 0 : Vector →L[ℝ] ℝ).differentiableAt
  have hs : DifferentiableAt ℝ slope (normal x.2) :=
    (hn.inv (by simp)).neg.smul side.differentiableAt
  have reg : DifferentiableAt ℝ e.speed (x.1,slope (normal x.2)) := by
    rw [slope_normal]; exact h
  exact hn.mul (reg.comp (normal x.2) ((differentiableAt_const x.1).prodMk hs))

theorem group_component (h : DifferentiableAt ℝ e.speed x) (j : Fin 2) :
    groupVelocity e x j.succ = -fderiv ℝ e.speed x (0,Pi.single j 1) := by
  let d : Angles := Pi.single j 1
  let a : Vector := Pi.single j.succ 1
  have path : HasDerivAt (fun t : ℝ => normal x.2+t • a) a 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const a).const_add (normal x.2)
  have path' : HasDerivAt (fun t : ℝ => (x.1,x.2+t • (-d))) ((0,-d) : Args) 0 := by
    simpa only [one_smul] using (hasDerivAt_const (0:ℝ) x.1).prodMk
      (((hasDerivAt_id' (0:ℝ)).smul_const (-d)).const_add x.2)
  have norm (t : ℝ) : normal x.2 + t • a = normal (x.2 + t • (-d)) := by
    funext k
    cases k using Fin.cases with
    | zero => simp [a,Pi.single_apply]
    | succ k => simp [a,d,Pi.single_apply,add_comm]
  have first : DifferentiableAt ℝ (homogeneous e x.1) (normal x.2 + (0:ℝ) • a) := by
    simpa using speed_diff h
  have second : DifferentiableAt ℝ e.speed (x.1,x.2 + (0:ℝ) • (-d)) := by simpa using h
  have left := first.hasFDerivAt.comp_hasDerivAt 0 path
  have right := second.hasFDerivAt.comp_hasDerivAt 0 path'
  have eq : homogeneous e x.1 ∘ (fun t : ℝ => normal x.2+t • a) =
      e.speed ∘ (fun t : ℝ => (x.1,x.2+t • (-d))) := by
    funext t
    simp only [Function.comp_apply,norm,wave_normal]
  rw [eq] at left
  have val := left.unique right
  rw [show ((0,-d) : Args) = -((0,d) : Args) by simp,map_neg] at val
  simpa only [zero_smul,add_zero] using val

theorem group_factor (h : DifferentiableAt ℝ e.speed x) (w : Angles) :
    groupFactor e x w = 1 - ∑ j : Fin 2, groupVelocity e x j.succ * w j := by
  have eq : ((0,w) : Args) = ∑ j : Fin 2, w j • ((0,Pi.single j 1) : Args) := by
    rw [Fin.sum_univ_two]
    apply Prod.ext
    · simp
    · funext j
      fin_cases j <;> simp [Pi.single_apply]
  rw [groupFactor,eq,map_sum,Fin.sum_univ_two,Fin.sum_univ_two,group_component h,group_component h]
  simp only [map_smul,smul_eq_mul]
  ring

#print axioms homogeneous_eigen
#print axioms genuine_eq
#print axioms group_factor
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave
end
