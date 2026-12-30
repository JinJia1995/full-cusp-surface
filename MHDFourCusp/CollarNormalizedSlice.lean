import MHDFourCusp.CollarCenteredSliceGeometry
import MHDFourCusp.CollarScaledSystem

/-! Normalization of the physical trace on a centered Cartesian slice. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell
open Cusp Cusp.LocalConstruction Cusp.FullShear MHD

def normalizedSlice (s c ε : ℝ) (f : Divergence.Field) (z : Strip.Point 2) :
    CollarScaled.Aux :=
  Aug.pair (ε⁻¹ • (f (centerJoin s c z) - MHD.rest)) ε

end MHDFourCusp.Terminal.EntranceCell
end
