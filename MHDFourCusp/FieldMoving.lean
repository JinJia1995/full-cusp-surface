import MHDFourCusp.FieldSecond
import MHDFourCusp.FieldColumn
import MHDFourCusp.CoefficientSmooth

/-!
# The moving column in the derivative of genuine nonlinearity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def dG (b : ℝ) (i : Family) := fderiv ℝ (genuine i) (background b) (col b i)

theorem fixed_derivative (hb : b ∈ fields) (i : Family) :
    deriv (eigenvalue i ∘ line b i) =ᶠ[𝓝 (0:ℝ)]
      fun t => fderiv ℝ (eigenvalue i) (line b i t) (col b i) := by
  filter_upwards [variation_oblique i (background_oblique hb)] with t ht
  have h : HasDerivAt (line b i) (col b i) t := by
    simpa only [one_smul] using (((hasDerivAt_id' t).smul_const (col b i)).const_add
      (background b))
  exact ((eigenvalue_smooth i ht).differentiableAt
    (by simp) |>.hasFDerivAt.comp_hasDerivAt t h).deriv

theorem moving_derivative (hb : b ∈ fields) (i : Family) :
    dG b i = hess b i i + fderiv ℝ (eigenvalue i) (background b) (dCol b i) := by
  have d := (along_line ((eigenvalue_smooth i (background_oblique hb)).fderiv_right
    (m := ∞) (by simp)) i).first
  have g := (along_line (G := genuine i)
    (PlaneEquations.speedDerivative_smooth i i (background_oblique hb)) i).first
  have p := d.clm_apply (column_change hb i)
  have e := d.clm_apply (hasDerivAt_const (0:ℝ) (col b i))
  have h := g.unique p
  have k := (speed_twice hb i i).second.unique
    (e.congr_of_eventuallyEq (fixed_derivative hb i))
  simp only [Function.comp_apply,line,variation_zero,map_zero,add_zero] at h k
  rw [dG,k]
  exact h

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.fixed_derivative
#print axioms MHDFourCusp.MHD.General.SingleBump.moving_derivative
