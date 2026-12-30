import MHDFourCusp.PressureOperator

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp
open PressureRows (Eigen)

theorem time_geometry_independent (b : Eigen) (z z' w : Q)
    (hv : w.2.2.1 = 0) :
    operator b z (Pi.single none w) = operator b z' (Pi.single none w) := by
  simp only [time_column, hv, smul_zero]

end MHDFourCusp.MHD.PressureWord
#print axioms MHDFourCusp.MHD.PressureWord.time_geometry_independent
