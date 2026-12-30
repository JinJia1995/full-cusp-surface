import MHDFourCusp.LowerMatrixUnits
import MHDFourCusp.SmallFrozenScale

/-!
# The energy in the fixed pressure unit

The commuted derivatives of spacing and tilt are multiplied by ε.
We retain the physical state derivative and the two residual columns
in their original units. The background coefficients are evaluated
at the state with residual columns divided by ε.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDensity
open Cusp
open PressureRows (Chart Eigen)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)

def scaled (ε : ℝ) (w : Q) : Q := (w.1,ε • w.2.1,w.2.2)

def raw (ε : ℝ) (q : Chart) (N : ℕ) (α : Word) (x : Point) :=
  StripNorm.density N α.length (q.J x) (scaled ε (jet α (state q) x)) (jet α q.Φ x)

end MHDFourCusp.MHD.PressureWord.SmallDensity
end
