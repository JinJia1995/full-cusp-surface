import MHDFourCusp.FieldTwice

/-!
# Directional product rules for the characteristic equation
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f g : ℝ → E} {a b u v : E}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E →L[ℝ] F} {M N : E →L[ℝ] F}

theorem Twice.apply (h : Twice L M N) (k : Twice f a b) :
    Twice (fun t => L t (f t)) (M (f 0) + L 0 a)
      (N (f 0) + M a + (M a + L 0 b)) := by
  refine ⟨?_,h.first.clm_apply k.first,?_⟩
  · filter_upwards [h.around,k.around] with t hl hf using hl.clm_apply hf
  · have e := (h.second.clm_apply k.first).add (h.first.clm_apply k.second)
    rw [h.first.deriv,k.first.deriv] at e
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [h.around,k.around] with t hl hf using deriv_clm_apply hl hf

theorem Twice.scale {w : ℝ → ℝ} {x y : ℝ} (h : Twice w x y) (a : E) :
    Twice (fun t => w t • a) (x • a) (y • a) := by
  refine ⟨?_,h.first.smul_const a,(h.second.smul_const a).congr_of_eventuallyEq ?_⟩
  · filter_upwards [h.around] with t hw using hw.smul_const a
  · filter_upwards [h.around] with t hw using (hw.hasDerivAt.smul_const a).deriv

theorem Twice.mul {f g : ℝ → ℝ} {x y z w : ℝ} (h : Twice f x y) (k : Twice g z w) :
    Twice (fun t => f t * g t) (x*g 0 + f 0*z)
      (y*g 0 + x*z + (x*z + f 0*w)) := by
  refine ⟨?_,h.first.mul k.first,?_⟩
  · filter_upwards [h.around,k.around] with t hf hg using hf.mul hg
  · have e := (h.second.mul k.first).add (h.first.mul k.second)
    rw [h.first.deriv,k.first.deriv] at e
    refine e.congr_of_eventuallyEq ?_
    filter_upwards [h.around,k.around] with t hf hg using deriv_mul hf hg

theorem Twice.zero (h : Twice f a b) (e : f =ᶠ[𝓝 (0:ℝ)] fun _ => 0) : a = 0 ∧ b = 0 :=
  ⟨h.first.deriv.symm.trans (e.deriv_eq.trans (deriv_const _ _)),
   h.second.deriv.symm.trans (e.deriv.deriv_eq.trans (by simp))⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.apply
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.scale
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.mul
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.zero
