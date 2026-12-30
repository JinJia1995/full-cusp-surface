import MHDFourCusp.GeoAmplitudeBounds
import MHDFourCusp.PressureTopUniform
import MHDFourCusp.ScaleSelection

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set
open PressureRows (Eigen)

theorem geo_range_scaled {e : Eigen} {K : Set Q} {D P ε : ℝ}
    (g : StripNorm.GeoRange (symbols e) K D P)
    (hD : 0 ≤ D) (he : 0 < ε) (hu : ε ≤ 1) :
    StripNorm.GeoRange (symbols (e.scaled ε)) K D (P/ε) :=
  ValueRate.geo_range_scaled g hD he hu

end MHDFourCusp.MHD.PressureWord
end

#print axioms MHDFourCusp.MHD.PressureWord.geo_range_scaled
