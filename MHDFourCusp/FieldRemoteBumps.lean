import MHDFourCusp.FieldRemoteRays

/-!
# Translated and rescaled copies of the pressure bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

variable {a x y : ℝ}

def copy (a c x : ℝ) := a * ψ ((x-c)/a)
def slope (a c x : ℝ) := deriv ψ ((x-c)/a)

theorem copy_even (a c x : ℝ) : copy a c (-x) = copy a (-c) x := by
  rw [copy,copy,show (-x-c)/a = -((x- -c)/a) by ring,Bump.even]

theorem copy_nonneg (ha : 0 < a) (c x : ℝ) : 0 ≤ copy a c x :=
  mul_nonneg ha.le (bump_nonnegative _)

theorem copy_smooth (a c : ℝ) : ContDiff ℝ ∞ (copy a c) :=
  contDiff_const.mul (Bump.smooth.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem scaled_deriv {F : ℝ → ℝ} (hf : ContDiff ℝ ∞ F) (a c d : ℝ) :
    deriv (fun x => d * F ((x-c)/a)) = fun x => d * (deriv F ((x-c)/a) * (1/a)) := by
  funext x
  exact ((hf.differentiable (by simp) _).hasDerivAt.comp x
    (((hasDerivAt_id' x).sub_const c).div_const a) |>.const_mul d).deriv

theorem copy_deriv (ha : 0 < a) (c x : ℝ) : HasDerivAt (copy a c) (slope a c x) x := by
  have h := ((copy_smooth a c).differentiable (by simp) x).hasDerivAt
  have e : deriv (copy a c) x = slope a c x := by
    unfold copy slope
    rw [scaled_deriv Bump.smooth]
    field_simp
  rwa [e] at h

theorem copy_zero (ha : 0 < a) (h : a ≤ |x-y|) :
    copy a y x = 0 ∧ slope a y x = 0 := by
  have e : 1 ≤ |(x-y)/a| := by rw [abs_div,abs_of_pos ha,one_le_div ha]; exact h
  simp [copy,slope,Bump.slope_eq,Bump.outside e]

theorem lower (x : ℝ) : -Bump.m ≤ deriv ψ x := by
  rcases eq_or_ne x q with e|h
  · rw [e,Bump.deriv_q]
  · exact (Bump.deriv_min h).le

theorem upper (x : ℝ) : deriv ψ x ≤ Bump.m := by
  have e := lower (-x)
  rw [bump.odd] at e
  exact neg_le_neg_iff.mp e

theorem core_third : 0 < deriv (deriv (deriv (copy ell 0))) point := by
  have h := (contDiff_infty_iff_deriv.mp Bump.smooth).2
  have g := (contDiff_infty_iff_deriv.mp h).2
  have e : deriv (copy ell 0) = fun x => 1*deriv ψ ((x-0)/ell) := by
    funext x
    rw [(copy_deriv ell_pos 0 x).deriv,slope,one_mul]
  rw [e,scaled_deriv h,show (fun x => 1*(deriv (deriv ψ) ((x-0)/ell) * (1/ell))) =
    fun x => 1/ell*deriv (deriv ψ) ((x-0)/ell) by funext x; ring,
    scaled_deriv g]
  dsimp only
  rw [sub_zero,point,mul_div_cancel_left₀ _ ell_pos.ne']
  have hp := Bump.third_q_pos
  have he := ell_pos
  positivity

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.copy_even
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.copy_nonneg
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.copy_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.scaled_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.copy_deriv
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.copy_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.lower
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.upper
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.core_third
