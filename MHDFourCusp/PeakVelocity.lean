import MHDFourCusp.PeakWindows

/-!
# Velocity profiles with prescribed linear and constant derivatives at the two labels
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def quadratic (c a x : ℝ) := c/2 * (x-a)^2
def linear (c a x : ℝ) := c * (x-a)
def tilt (v : ℝ → ℝ) := join (quadratic (v 1) q) (quadratic (v (-1)) (-q))
def height (u : ℝ → ℝ) := join (linear (u 1) q) (linear (u (-1)) (-q))

theorem tilt_local (v : ℝ → ℝ) : Local (tilt v) := by
  apply local_join <;> unfold quadratic <;> fun_prop

theorem height_local (u : ℝ → ℝ) : Local (height u) := by
  apply local_join <;> unfold linear <;> fun_prop

theorem quadratic_deriv (c a x : ℝ) : deriv (quadratic c a) x = c*(x-a) := by
  unfold quadratic
  rw [(((hasDerivAt_id' x).sub_const a).pow 2 |>.const_mul (c/2)).deriv]
  norm_num
  ring

theorem linear_deriv (c a x : ℝ) : deriv (linear c a) x = c := by
  unfold linear
  rw [(((hasDerivAt_id' x).sub_const a).const_mul c).deriv,mul_one]

theorem tilt_deriv (v : ℝ → ℝ) (i : Family) :
    ∀ᶠ x in 𝓝 (a₀ i), deriv (tilt v) x = v i.sign * (x-a₀ i) := by
  have e : tilt v =ᶠ[𝓝 (a₀ i)] quadratic (v i.sign) (a₀ i) := by
    rcases i.sign_cases with h|h
    · rw [a₀,h,one_mul]; exact join_right _ _
    · rw [a₀,h,neg_one_mul]; exact join_left _ _
  exact e.deriv.mono fun x h => h.trans (quadratic_deriv _ _ _)

theorem height_deriv (u : ℝ → ℝ) (i : Family) :
    ∀ᶠ x in 𝓝 (a₀ i), deriv (height u) x = u i.sign := by
  have e : height u =ᶠ[𝓝 (a₀ i)] linear (u i.sign) (a₀ i) := by
    rcases i.sign_cases with h|h
    · rw [a₀,h,one_mul]; exact join_right _ _
    · rw [a₀,h,neg_one_mul]; exact join_left _ _
  exact e.deriv.mono fun x h => h.trans (linear_deriv _ _ _)

def path (U V : ℝ → ℝ) (t x : ℝ) := t * U x + t^2 * V x

theorem path_local {U V : ℝ → ℝ} (h : Local U) (g : Local V) (t : ℝ) : Local (path U V t) := by
  refine ⟨(contDiff_const.mul h.smooth).add (contDiff_const.mul g.smooth),?_⟩
  intro x hx
  rw [path,h.off x hx,g.off x hx,mul_zero,mul_zero,zero_add]

theorem path_zero (U V : ℝ → ℝ) : path U V 0 = 0 := by ext; simp [path]

theorem path_deriv {U V : ℝ → ℝ} (h : Local U) (g : Local V) (t x : ℝ) :
    deriv (path U V t) x = t*deriv U x+t^2*deriv V x :=
  (((h.smooth.differentiable (by simp) x).hasDerivAt.const_mul t).add
    ((g.smooth.differentiable (by simp) x).hasDerivAt.const_mul (t^2))).deriv

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.tilt_local
#print axioms MHDFourCusp.MHD.General.OnePeak.height_local
#print axioms MHDFourCusp.MHD.General.OnePeak.quadratic_deriv
#print axioms MHDFourCusp.MHD.General.OnePeak.linear_deriv
#print axioms MHDFourCusp.MHD.General.OnePeak.tilt_deriv
#print axioms MHDFourCusp.MHD.General.OnePeak.height_deriv
#print axioms MHDFourCusp.MHD.General.OnePeak.path_local
#print axioms MHDFourCusp.MHD.General.OnePeak.path_zero
#print axioms MHDFourCusp.MHD.General.OnePeak.path_deriv
