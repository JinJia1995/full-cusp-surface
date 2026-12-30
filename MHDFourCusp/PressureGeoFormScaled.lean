import MHDFourCusp.PressureFirstScaled

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set
open PressureRows (Eigen)

theorem geo_form_cost_scaled {e : Eigen} {K : Set Q} {D P F ε : ℝ}
    (g : StripNorm.GeoFormCost (symbols e) Top.form K D P F)
    (hD : 0 ≤ D) (he : 0 < ε) (hu : ε ≤ 1) :
    StripNorm.GeoFormCost (symbols (e.scaled ε)) Top.form K D (P/ε) (F/ε^4) :=
  ValueRate.geo_form_cost_scaled g hD he hu

end MHDFourCusp.MHD.PressureWord
end

#print axioms MHDFourCusp.MHD.PressureWord.geo_form_cost_scaled
