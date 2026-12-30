import MHDFourCusp.PressureShape

/-!
# Derivatives of the spacing in the pressure coordinate

The incoming label is denoted by a, the pressure label by α. We write
j for the incoming spacing and μ for the derivative of α with respect
to a. The first formula uses ∂α = μ⁻¹ ∂a. The time formula includes
the drift term −σ ∂α. Neither calculation divides by j, so the formulas
hold at the final time.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.Window
open MHD MHD.PlaneEquations MHD.Pressure Set Filter Topology
open scoped ContDiff

variable {i : Family} {U : Field} {l t b x d r : ℝ} {q : Point}
  (w : Window i U l t b x d r)

/-- The incoming derivatives evaluated at the inverse pressure label.
The derivative indexed by (k,m) is taken before the substitution. -/
def j (k m : ℕ) : Scalar := fun z => w.ch.position (k+1) m (w.H z)
def μjet (k m : ℕ) : Scalar := fun z => w.P.F (k+1) m (w.H z) / d

def Jα : Scalar := fun z =>
  w.j 1 0 z / (w.μjet 0 0 z)^2 - w.j 0 0 z * w.μjet 1 0 z / (w.μjet 0 0 z)^3

def Jαα : Scalar := fun z =>
  w.j 2 0 z / (w.μjet 0 0 z)^3 -
  (3 * w.j 1 0 z * w.μjet 1 0 z + w.j 0 0 z * w.μjet 2 0 z) / (w.μjet 0 0 z)^4 +
  3 * w.j 0 0 z * (w.μjet 1 0 z)^2 / (w.μjet 0 0 z)^5

def Jt : Scalar := fun z =>
  w.j 0 1 z / w.μjet 0 0 z - w.j 0 0 z * w.μjet 0 1 z / (w.μjet 0 0 z)^2 -
  w.σ z * w.Jα z

theorem μjet_pos (hq : q ∈ outgoing (Ioc l t) r) : 0 < w.μjet 0 0 q :=
  w.μ_pos hq

theorem j_label (hq : q ∈ outgoing (Ioc l t) r) (k m : ℕ) :
    HasDerivAt (fiber (w.j k m) q.1) (w.j (k+1) m q * (w.μjet 0 0 q)⁻¹) q.2 := by
  have h := (w.ch.trajectory.label_derivative (w.maps hq).1 (w.maps hq).2 (k+1) m).comp
    q.2 (w.label_inverse hq)
  exact h

theorem μjet_label (hq : q ∈ outgoing (Ioc l t) r) (k m : ℕ) :
    HasDerivAt (fiber (w.μjet k m) q.1) (w.μjet (k+1) m q * (w.μjet 0 0 q)⁻¹) q.2 := by
  have h := ((w.P.trace.label_derivative (w.maps hq).1 (w.maps hq).2 (k+1) m).div_const d).comp
    q.2 (w.label_inverse hq)
  exact h

theorem J_label (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (fiber w.J q.1) (w.Jα q) q.2 := by
  have hn := (w.μjet_pos hq).ne'
  refine ((w.j_label hq 0 0).div (w.μjet_label hq 0 0) hn).congr_deriv ?_
  simp only [Jα,fiber,Nat.zero_add]
  field_simp
  ring

theorem Jα_label (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (fiber w.Jα q.1) (w.Jαα q) q.2 := by
  have hn := (w.μjet_pos hq).ne'
  have hd := w.μjet_label hq 0 0
  have h₁ := (w.j_label hq 1 0).div (hd.pow 2) (pow_ne_zero 2 hn)
  have h₂ := ((w.j_label hq 0 0).mul (w.μjet_label hq 1 0)).div (hd.pow 3) (pow_ne_zero 3 hn)
  refine (h₁.sub h₂).congr_deriv ?_
  simp only [Jαα,fiber,Nat.zero_add,one_add_one_eq_two,Nat.reduceSub,Nat.cast_ofNat]
  field_simp
  ring

theorem J_label_twice (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivAt (deriv (fiber w.J q.1)) (w.Jαα q) q.2 := by
  apply (w.Jα_label hq).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hq.2] with y hy
  exact (w.J_label (show (q.1,y) ∈ outgoing (Ioc l t) r from ⟨hq.1,hy⟩)).deriv

theorem j_time (hq : q ∈ outgoing (Ioc l t) r) (k m : ℕ) :
    HasDerivWithinAt (fun s => w.j k m (s,q.2))
      (w.j k (m+1) q - w.j (k+1) m q * w.σ q / w.μjet 0 0 q) (Ioc l t) q.1 := by
  have hv := (w.ch.trajectory.gradient (k+1) m _ (w.maps hq)).comp_hasDerivWithinAt q.1
    (w.derivative_H hq) (w.line_maps hq)
  refine hv.congr_deriv ?_
  rw [Mixed.differential_apply]
  simp only [j,μjet,μ,PressureJets.μ]
  ring

theorem μjet_time (hq : q ∈ outgoing (Ioc l t) r) (k m : ℕ) :
    HasDerivWithinAt (fun s => w.μjet k m (s,q.2))
      (w.μjet k (m+1) q - w.μjet (k+1) m q * w.σ q / w.μjet 0 0 q) (Ioc l t) q.1 := by
  have hv := (w.P.trace.gradient (k+1) m _ (w.maps hq)).comp_hasDerivWithinAt q.1
    (w.derivative_H hq) (w.line_maps hq)
  refine (hv.div_const d).congr_deriv ?_
  rw [Mixed.differential_apply]
  simp only [μjet,μ,PressureJets.μ]
  ring

theorem J_time (hq : q ∈ outgoing (Ioc l t) r) :
    HasDerivWithinAt (fun s => w.J (s,q.2)) (w.Jt q) (Ioc l t) q.1 := by
  have hn := (w.μjet_pos hq).ne'
  refine ((w.j_time hq 0 0).div (w.μjet_time hq 0 0) hn).congr_deriv ?_
  simp only [Jt,Jα,Nat.zero_add]
  field_simp
  ring

theorem σ_eq (hq : q ∈ outgoing (Ioc l t) r) :
    w.σ q = w.P.F 0 1 (w.H q) / d := by
  have h := w.maps hq
  have hs := (w.ch.value.smooth.differentiableOn (by simp) _ h).hasFDerivWithinAt
  have hf := (coord p).hasFDerivAt.comp_hasFDerivWithinAt _ hs
  have hu := unique_closed _ _ _ _ h
  have h₁ := (w.P.trace.gradient 0 0 _ h).fderivWithin hu
  have h₂ := (hf.congr (fun _ hz => w.P.state w.ch hz) (w.P.state w.ch h)).fderivWithin hu
  have he := h₁.symm.trans h₂
  have ht := DFunLike.congr_fun he ((1,0) : Point)
  rw [Mixed.differential_apply,ContinuousLinearMap.comp_apply,mul_one,mul_zero,add_zero] at ht
  change w.P.F 0 1 (w.H q) = coord p (w.ch.dz (w.H q) (1,0)) at ht
  rw [ht,w.ch.state_time w.domain w.ne h,div_eq_inv_mul]
  rfl

end MHDFourCusp.Terminal.Window
end
