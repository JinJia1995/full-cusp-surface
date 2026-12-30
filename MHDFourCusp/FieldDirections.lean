import MHDFourCusp.FieldAction
import MHDFourCusp.PlaneEquations

/-!
# Directional derivatives at the same background
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open PlaneEquations (speedDerivative)
variable {b : ℝ}

def dRow (b : ℝ) (i j : Family) := fderiv ℝ (magnetosonicRow i) (background b) (col b j)
def dCol (b : ℝ) (i : Family) := fderiv ℝ (column i) (background b) (col b i)
def hess (b : ℝ) (i j : Family) := deriv (deriv (eigenvalue i ∘ line b j)) 0
def dSpeed (b : ℝ) (i j : Family) := speedDerivative i (background b) j

theorem along_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : State → F} (h : ContDiffAt ℝ ∞ G (background b)) (j : Family) :
    Twice (G ∘ line b j) (fderiv ℝ G (background b) (col b j))
      (deriv (deriv (G ∘ line b j)) 0) := by
  have hc : ContDiff ℝ ∞ (line b j) := contDiff_const.add (contDiff_id.smul contDiff_const)
  have h₀ : ContDiffAt ℝ ∞ G (line b j 0) := by simpa [line]
  exact Twice.of_smooth (h₀.comp 0 hc.contDiffAt)
    (by
      have e := (h₀.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
        (variation_deriv j (background b))
      simpa only [line,variation_zero] using e)

theorem row_twice (hb : b ∈ fields) (i j : Family) :
    Twice (magnetosonicRow i ∘ line b j) (dRow b i j)
      (deriv (deriv (magnetosonicRow i ∘ line b j)) 0) :=
  along_line (magnetosonicRow_smooth i (background_oblique hb)) j

theorem speed_twice (hb : b ∈ fields) (i j : Family) :
    Twice (eigenvalue i ∘ line b j) (dSpeed b i j) (hess b i j) :=
  along_line (eigenvalue_smooth i (background_oblique hb)) j

theorem column_change (hb : b ∈ fields) (i : Family) :
    HasDerivAt (column i ∘ line b i) (dCol b i) 0 :=
  (along_line (column_smooth i (background_oblique hb)) i).first

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.along_line
#print axioms MHDFourCusp.MHD.General.SingleBump.row_twice
#print axioms MHDFourCusp.MHD.General.SingleBump.speed_twice
#print axioms MHDFourCusp.MHD.General.SingleBump.column_change
