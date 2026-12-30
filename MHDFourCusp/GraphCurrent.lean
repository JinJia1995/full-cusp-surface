import MHDFourCusp.PressureCell
import MHDFourCusp.PressureChart

/-!
# Physical currents on a variable time graph

Write physical time as θ R(x). The spatial current acquires the
Jacobian R. Its longitudinal derivative contains R' times the flux.
The derivative in θ of the tilted time component cancels precisely
this term, as well as the change in the argument of the flux.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy
open PressureRows (HasD D)
open Set Filter Topology
open scoped ContDiff

def clock : Point →L[ℝ] ℝ := ContinuousLinearMap.proj none
def axis : Point →L[ℝ] ℝ := ContinuousLinearMap.proj (some 0)
def push (R : ℝ → ℝ) (x : Point) : Point := x + (clock x * (R (axis x) - 1)) • vec .t

def lift (R : ℝ → ℝ) (F : Flux) : Flux
  | .t => fun x => F .t (push R x) - clock x * deriv R (axis x) * F .a (push R x)
  | .a => fun x => R (axis x) * F .a (push R x)
  | .y i => fun x => R (axis x) * F (.y i) (push R x)

@[simp] theorem clock_t : clock (vec .t) = 1 := by simp [clock,vec,Cartesian.e]
@[simp] theorem clock_a : clock (vec .a) = 0 := by simp [clock,vec,Cartesian.e]
@[simp] theorem clock_y (i) : clock (vec (.y i)) = 0 := by simp [clock,vec,Cartesian.e]
@[simp] theorem axis_t : axis (vec .t) = 0 := by simp [axis,vec,Cartesian.e]
@[simp] theorem axis_a : axis (vec .a) = 1 := by simp [axis,vec,Cartesian.e]
@[simp] theorem axis_y (i) : axis (vec (.y i)) = 0 := by simp [axis,vec,Cartesian.e]

variable {R : ℝ → ℝ} {F : Flux} {x : Point} {b : Box} {s : ℝ}

@[simp] theorem clock_event (t : ℝ) (z : Space) : clock (event t z) = t := by
  rw [event,map_add,map_smul,clock_t,smul_eq_mul,mul_one]
  exact add_zero _

@[simp] theorem axis_event (t : ℝ) (z : Space) : axis (event t z) = z 0 := by
  rw [event,map_add,map_smul,axis_t,smul_zero,zero_add]
  rfl

@[simp] theorem clock_push : clock (push R x) = clock x * R (axis x) := by
  rw [push,map_add,map_smul,clock_t,smul_eq_mul]
  ring

@[simp] theorem axis_push : axis (push R x) = axis x := by
  rw [push,map_add,map_smul,axis_t,smul_zero,add_zero]

theorem push_event (R : ℝ → ℝ) (t : ℝ) (z : Space) :
    push R (event t z) = event (t*R (z 0)) z := by
  rw [push,clock_event,axis_event,event,event,add_right_comm,← add_smul]
  congr 2
  ring

theorem push_smooth (hr : ContDiff ℝ 2 R) : ContDiff ℝ 1 (push R) :=
  contDiff_id.add ((clock.contDiff.mul
    (((hr.of_le (by decide : (1:WithTop ℕ∞) ≤ 2)).comp axis.contDiff).sub
      contDiff_const)).smul contDiff_const)

theorem slope_smooth (hr : ContDiff ℝ 2 R) : ContDiff ℝ 1 (deriv R) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) R from hr)).2.2

theorem lift_smooth (hr : ContDiff ℝ 2 R)
    (hf : ∀ j, ContDiffAt ℝ 1 (F j) (push R x)) (j : Dir) :
    ContDiffAt ℝ 1 (lift R F j) x := by
  have hd := (slope_smooth hr).comp axis.contDiff
  have h := fun k => (hf k).comp x (push_smooth hr).contDiffAt
  have hp : ContDiff ℝ 1 (R ∘ axis) := (hr.of_le (by decide)).comp axis.contDiff
  cases j with
  | t => exact (h .t).sub ((clock.contDiff.contDiffAt.mul hd.contDiffAt).mul (h .a))
  | a => exact hp.contDiffAt.mul (h .a)
  | y i => exact hp.contDiffAt.mul (h (.y i))

theorem lift_regular (hr : ContDiff ℝ 2 R)
    (hf : b.On (fun x => ∀ j, ContDiffAt ℝ 1 (F j) (push R x)))
    (hp : ∀ i, Function.Periodic (F (.y i)) (b.shift i)) :
    b.RegularFlux (lift R F) := by
  refine ⟨fun t ht z hz => lift_smooth hr (hf t ht z hz),?_⟩
  intro i x
  have hc : clock (b.shift i) = 0 := by simp [Box.shift]
  have ha : axis (b.shift i) = 0 := by simp [Box.shift]
  have he : push R (x + b.shift i) = push R x + b.shift i := by
    simp only [push,map_add,hc,ha,add_zero]
    rw [add_right_comm]
  simp only [lift,he,hp i (push R x),map_add,ha,add_zero]

theorem lin (x v : Point) (L : Point →L[ℝ] ℝ) : HasD x v L (L v) :=
  ⟨L.differentiableAt,by rw [D,L.fderiv]⟩

theorem mulD {f g : Point → ℝ} {v : Point} {a b : ℝ}
    (h : HasD x v f a) (k : HasD x v g b) :
    HasD x v (fun p => f p * g p) (a * g x + f x * b) := h.smul k

theorem chainD {f : Point → ℝ} {v : Point} {a : ℝ}
    (h : HasD x v f a) (k : DifferentiableAt ℝ R (f x)) :
    HasD x v (fun p => R (f p)) (a * deriv R (f x)) :=
  (show HasD (f x) a R (a * deriv R (f x)) from
    ⟨k,by rw [D,show a = a • (1:ℝ) from (mul_one _).symm,map_smul,← fderiv_deriv,
      smul_eq_mul,smul_eq_mul,mul_one]⟩).comp h

theorem push_D (hr : ContDiff ℝ 2 R) (x v : Point) :
    HasD x v (push R) (v + (clock v * (R (axis x)-1) +
      clock x * (axis v * deriv R (axis x))) • vec .t) := by
  have idd : HasD x v (fun p => p) v :=
    ⟨differentiableAt_id,by simp [D]⟩
  have h := (chainD (lin x v axis) (hr.differentiable (by decide) (axis x))).sub
    (HasD.const x v 1)
  refine (idd.add ((mulD (lin x v clock) h).smul (HasD.const x v (vec .t)))).change ?_
  rw [smul_zero,add_zero,sub_zero]

theorem push_t (hr : ContDiff ℝ 2 R) (x : Point) :
    HasD x (vec .t) (push R) (R (axis x) • vec .t) := by
  apply (push_D hr x _).change
  rw [clock_t,axis_t,zero_mul,mul_zero,add_zero,one_mul,sub_smul,one_smul,add_sub_cancel]

theorem push_a (hr : ContDiff ℝ 2 R) (x : Point) :
    HasD x (vec .a) (push R) (vec .a + (clock x * deriv R (axis x)) • vec .t) := by
  apply (push_D hr x _).change
  rw [clock_a,axis_a,zero_mul,zero_add,one_mul]

theorem push_y (hr : ContDiff ℝ 2 R) (x : Point) (i : Fin 2) :
    HasD x (vec (.y i)) (push R) (vec (.y i)) := by
  apply (push_D hr x _).change
  rw [clock_y,axis_y,zero_mul,zero_mul,mul_zero,add_zero,zero_smul,add_zero]

theorem diagonal_t (hr : ContDiff ℝ 2 R)
    (hf : ∀ j, DifferentiableAt ℝ (F j) (push R x)) :
    diagonal (lift R F) .t x = R (axis x) * diagonal F .t (push R x)
      - (deriv R (axis x) * F .a (push R x)
        + clock x * deriv R (axis x) * (R (axis x) * D (vec .t) (F .a) (push R x))) := by
  have hd := chainD (lin x (vec .t) axis)
    ((slope_smooth hr).differentiable (by decide) (axis x))
  have hu (j) := (HasD.eval (hf j) _).comp (push_t hr x)
  have e := ((hu .t).sub (mulD (mulD (lin _ _ clock) hd) (hu .a))).value
  simp only [axis_t,clock_t,D,zero_mul,one_mul,mul_zero,add_zero,map_smul,smul_eq_mul] at e
  exact e

theorem diagonal_a (hr : ContDiff ℝ 2 R)
    (hf : ∀ j, DifferentiableAt ℝ (F j) (push R x)) :
    diagonal (lift R F) .a x = deriv R (axis x) * F .a (push R x) +
      R (axis x) * (diagonal F .a (push R x) +
        clock x * deriv R (axis x) * D (vec .t) (F .a) (push R x)) := by
  have h₁ := chainD (lin x (vec .a) axis) (hr.differentiable (by decide) (axis x))
  have h₂ := (HasD.eval (hf .a) _).comp (push_a hr x)
  have e := (mulD h₁ h₂).value
  simp only [axis_a,D,one_mul,map_add,map_smul,smul_eq_mul] at e
  exact e

theorem diagonal_y (hr : ContDiff ℝ 2 R)
    (hf : ∀ j, DifferentiableAt ℝ (F j) (push R x)) (i) :
    diagonal (lift R F) (.y i) x = R (axis x) * diagonal F (.y i) (push R x) := by
  have h₁ := chainD (lin x (vec (.y i)) axis) (hr.differentiable (by decide) (axis x))
  have h₂ := (HasD.eval (hf (.y i)) _).comp (push_y hr x i)
  have e := (mulD h₁ h₂).value
  simp only [axis_y,D,zero_mul,zero_add] at e
  exact e

theorem divergence (hr : ContDiff ℝ 2 R)
    (hf : ∀ j, DifferentiableAt ℝ (F j) (push R x)) :
    totalDiv (lift R F) x = R (axis x) * totalDiv F (push R x) := by
  simp only [totalDiv,spaceDiv,diagonal_t hr hf,diagonal_a hr hf,diagonal_y hr hf,
    ← Finset.mul_sum]
  ring

end MHDFourCusp.MHD.CartesianEnergy
end
