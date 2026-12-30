import MHDFourCusp.PeakCompression

/-!
# Uniform local cubic remainders for the two pairs of coincident labels
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Localization (Minimum)
variable {f : ℝ → ℝ} {x τ : ℝ}

theorem remainder (h : Minimum f x τ) :
    ∃ C > (0:ℝ), ∀ᶠ y in 𝓝 x,
      |f y - (f x + deriv (deriv f) x / 2 * (y-x)^2)| ≤ C * |y-x|^3 := by
  have hf := (contDiff_infty.mp h.smooth 3).contDiffOn (s := univ)
  have g := (taylor_isLittleO (n := 3) convex_univ (mem_univ x) hf).bound zero_lt_one
  rw [nhdsWithin_univ] at g
  let d := deriv (deriv (deriv f)) x / 6
  refine ⟨1+|d|,by positivity,?_⟩
  filter_upwards [g] with y hy
  have e : taylorWithinEval f 3 univ x y =
      f x + deriv (deriv f) x / 2 * (y-x)^2 + d*(y-x)^3 := by
    rw [taylorWithinEval_succ f 2,taylorWithinEval_succ f 1,taylorWithinEval_succ f 0,
      taylor_within_zero_eval]
    simp only [iteratedDerivWithin_univ,iteratedDeriv_succ,iteratedDeriv_zero,
      h.critical,smul_eq_mul]
    norm_num [Nat.factorial,d]
    ring
  rw [Real.norm_eq_abs,Real.norm_eq_abs,e,abs_pow,one_mul] at hy
  rw [show f y-(f x+deriv (deriv f) x/2*(y-x)^2) =
    f y-(f x+deriv (deriv f) x/2*(y-x)^2+d*(y-x)^3)+d*(y-x)^3 by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_pow,add_mul,one_mul]
  exact add_le_add_right hy _

theorem taylor_at (i : Family) :
    ∃ C > (0:ℝ), ∀ᶠ x in 𝓝 (a₀ i),
      curvature/4 * (x-a₀ i)^2 ≤ pureSlope i x + peak ∧
      |pureSlope i x - (-peak + curvature/2 * (x-a₀ i)^2)| ≤ C * |x-a₀ i|^3 := by
  obtain ⟨C,hC,g⟩ := remainder (minimum i)
  refine ⟨C,hC,?_⟩
  filter_upwards [(minimum i).near,g] with x lo hi
  rw [value,curvature_eq,sub_neg_eq_add] at lo
  rw [value,curvature_eq] at hi
  exact ⟨lo,hi⟩

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.remainder
#print axioms MHDFourCusp.MHD.General.OnePeak.taylor_at
