import MHDFourCusp.FieldLine

/-!
# The physical symbol and both of its variations
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def firstAction (b : ℝ) (j k : Family) :=
  c b j • col b k + four (gamma*c b k) (-1+(w b j-1)*w b k) (b*w b k) (w b j*c b k)

def secondAction (b : ℝ) (j k : Family) :=
  four 0 (1+gamma+(1+gamma-2*w b j)*w b k) (-b*(1+gamma)*w b k) 0

theorem first_mem (b : ℝ) (j k : Family) : firstAction b j k ∈ PlaneBlock.tangent :=
  PlaneBlock.tangent.add_mem
    (PlaneBlock.tangent.smul_mem _ (PlaneBlock.column_mem k (background_mag2 b)))
    (four_mem _ _ _ _)

theorem action_line (hb : b ∈ fields) (j k : Family) (t : ℝ) :
    longitudinal (line b j t) (col b k) =
    (0+t*c b j) • col b k +
      four ((1+t*gamma)*c b k)
        ((rho (line b j t))⁻¹ * (1+w b k+t*(w b j*w b k)))
        ((rho (line b j t))⁻¹ * (-b*w b k))
        (c b k - b*(-(b*w b k)/c b k) + t*(w b j*c b k)) := by
  have ht := PlaneBlock.column_mem k (background_mag2 b)
  apply PlaneBlock.read_inj (PlaneBlock.tangent_preserved (line_plane b j t).2.2.2 ht)
    (PlaneBlock.tangent.add_mem (PlaneBlock.tangent.smul_mem _ ht) (four_mem _ _ _ _))
  rw [PlaneBlock.read_symbol (line_plane b j t) ht,map_add,map_smul,four_read,
    pressure_column k hb]
  unfold PlaneBlock.action
  rw [line_pressure,line_velocity,line_magnetic hb]
  funext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.first_mem
#print axioms MHDFourCusp.MHD.General.SingleBump.action_line
