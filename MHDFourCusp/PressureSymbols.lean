import MHDFourCusp.PressureSmoothPacked
import Coefficients

/-! The physical symbols do not depend on the multiplier construction. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp
open PressureRows (Eigen)

def symbols (b : Eigen) : Normal.Symbols (Fin 2) State :=
  ⟨b.vector,b.speed,b.M,transverse,b.ℓ⟩

end MHDFourCusp.MHD.PressureWord
end
