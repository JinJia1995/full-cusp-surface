import MHDFourCusp.FieldSelf
import MHDFourCusp.FieldProjected

/-!
# Rest-state formulas for the interaction coefficients
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def proj (b : ℝ) (i : Family) := 1 / (2*(1+w b i^2))

theorem proj_pos (b : ℝ) (i : Family) : 0 < proj b i := by unfold proj; positivity

theorem A_eq (hb : b ∈ fields) (i j k : Family) :
    A b i j k = c b j*(if i = k then 1 else 0) + proj b i *
      (gamma*c b k + c b i*(-1+(w b j-1)*w b k)
        - b^2*w b i*w b k/c b i + w b i*w b j*c b k) := by
  rw [A,firstAction,row,col,map_add,map_smul,smul_eq_mul,
    magnetosonicRow_pair i k (background_oblique hb),four_row hb,proj]
  ring

theorem quadratic_eq (hb : b ∈ fields) (i : Family) :
    quadratic b i = proj b i * (c b i*(1+gamma+(1+gamma-2*w b i)*w b i)
      + b^2*(1+gamma)*w b i^2/c b i) := by
  rw [quadratic,secondAction,row,four_row hb,proj]
  ring

def Y₁ (b : ℝ) (i : Family) := -proj b i * L b i / A b i i i
def Y₂ (b : ℝ) (i : Family) :=
  -∑ j ∈ Finset.univ.erase i, N b i j * proj b j / Δ b i j
def Y₃ (b : ℝ) (i : Family) :=
  -∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
    A b i j k * proj b j * proj b k / (proj b i * Δ b i k)

def Y (b : ℝ) (i : Family) := Y₁ b i + Y₂ b i + Y₃ b i

def Z (b : ℝ) (i j k : Family) := proj b j * proj b k / proj b i *
  (c b k - c b j) * (A b i j k / Δ b i k - A b i k j / Δ b i j)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.proj_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.A_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.quadratic_eq
