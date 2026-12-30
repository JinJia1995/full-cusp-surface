import MHDFourCusp.PeakControl

/-!
# Solving for the two velocity jets on each side of the pressure bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def onset (a b : ℝ) := (slow b₀*a-fast b₀*b)/(fast b₀-slow b₀)

def formula (f v u : ℝ) :=
  loss curvature (Hc*f*v) (Hc*f*u) / peak^2

theorem formula_eq (f w u : ℝ) (hw : 0 ≤ w) :
    formula f (peak*Real.sqrt (2*curvature*w)/Hc) (peak^2*u/Hc) = f*u-f^2*w := by
  have hp := peak_pos
  have hk := curvature_pos
  have hH := Hc_pos
  have h := Real.sq_sqrt (show 0 ≤ 2*curvature*w by positivity)
  unfold formula loss
  rw [show Hc*f*(peak*Real.sqrt (2*curvature*w)/Hc) = f*peak*Real.sqrt (2*curvature*w)
      by field_simp; ring,
    show Hc*f*(peak^2*u/Hc) = f*peak^2*u by field_simp; ring,mul_pow _ (Real.sqrt _),h]
  field_simp
  ring

theorem solve_two (a b D : ℝ) (h : onset a b ≤ D) :
    ∃ v u, formula (fast b₀) v u = D+a ∧ formula (slow b₀) v u = D+b ∧
      (D = onset a b → v = 0) := by
  let f := fast b₀
  let s := slow b₀
  have hf : 0 < f := fast_pos critical_mem
  have hs : 0 < s := slow_pos critical_mem
  have gap : 0 < f-s := speed_gap
  let w := (D-onset a b)/(f*s)
  let u := (D+a)/f+f*w
  have hw := div_nonneg (sub_nonneg.mpr h) (mul_pos hf hs).le
  refine ⟨peak*Real.sqrt (2*curvature*w)/Hc,peak^2*u/Hc,?_,?_,?_⟩
  · rw [formula_eq _ _ _ hw]
    change f*u - f^2*w = _
    unfold u
    rw [mul_add,mul_div_cancel₀ _ hf.ne']
    ring
  · rw [formula_eq _ _ _ hw]
    change s*u - s^2*w = _
    unfold u w
    change s*((D+a)/f+f*((D-(s*a-f*b)/(f-s))/(f*s))) -
      s^2*((D-(s*a-f*b)/(f-s))/(f*s)) = D+b
    field_simp
    ring
  · intro e
    have z : w = 0 := by unfold w; rw [e,sub_self,_root_.zero_div]
    simp [z]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.formula_eq
#print axioms MHDFourCusp.MHD.General.OnePeak.solve_two
