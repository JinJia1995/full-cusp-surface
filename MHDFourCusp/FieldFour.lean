import MHDFourCusp.FieldDensity

/-!
# Four active components in the physical state space
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open PlaneBlock (Plane tangent read read_inj read_symbol column_mem mem_tangent)

def axis (k : Slot) : State := EuclideanSpace.single k 1

def four (x y z h : ℝ) := x • axis p + y • axis (v 0) + z • axis (v 1) + h • axis (mag 1)

theorem four_mem (x y z h : ℝ) : four x y z h ∈ PlaneBlock.tangent := by
  simp [four,mem_tangent,axis,EuclideanSpace.single_apply,p,v,mag,S]

theorem four_read (x y z h : ℝ) : PlaneBlock.read (four x y z h) = ![x,y,z,h] := by
  simp [PlaneBlock.read_apply,four,axis,EuclideanSpace.single_apply,p,v,mag]

theorem four_row {b : ℝ} (hb : b ∈ fields) (i : Family) (x y z h : ℝ) :
    magnetosonicRow i (background b) (four x y z h) =
      (x + c b i*y + (-(b*w b i)/c b i)*z + w b i*h)/(2*(1+w b i^2)) := by
  rw [pressure_dual i hb]
  simp [four,axis,EuclideanSpace.single_apply,p,v,mag]

theorem Twice.four {x y z h : ℝ → ℝ} {a b c d e f g k : ℝ}
    (hx : Twice x a b) (hy : Twice y c d) (hz : Twice z e f) (hh : Twice h g k) :
    Twice (fun t => four (x t) (y t) (z t) (h t)) (four a c e g) (four b d f k) :=
  (((hx.scale (axis p)).add (hy.scale (axis (v 0)))).add
    (hz.scale (axis (v 1)))).add (hh.scale (axis (mag 1)))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.four_mem
#print axioms MHDFourCusp.MHD.General.SingleBump.four_read
#print axioms MHDFourCusp.MHD.General.SingleBump.four_row
#print axioms MHDFourCusp.MHD.General.SingleBump.Twice.four
