import MHDFourCusp.FieldQuadrature

/-!
# Integral intervals for the right-going slow wave
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem integral_4 :
    Milli (normCross .rightSlow .leftFast .leftSlow) 416 425 := by
  refine cross_interval ((show 0 < fs by norm_num [fs]).trans_le gap_sf)
    (by decide +kernel) ?_
  decide +kernel

theorem integral_5 :
    Milli (normCross .rightSlow .leftFast .rightFast) 433 437 := by
  refine cross_interval ((show 0 < fs by norm_num [fs]).trans_le gap_sf)
    (by decide +kernel) ?_
  decide +kernel

theorem integral_6 :
    Milli (normCross .rightSlow .leftSlow .rightFast) 750 762 := by
  refine cross_interval ((show 0 < ss by norm_num [ss]).trans_le gap_ss)
    (by decide +kernel) ?_
  decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.integral_4
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_5
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_6
