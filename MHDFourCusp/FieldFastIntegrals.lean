import MHDFourCusp.FieldQuadrature

/-!
# Integral intervals for the right-going fast wave
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem integral_1 :
    Milli (normCross .rightFast .leftFast .leftSlow) 276 286 := by
  refine cross_interval ((show 0 < ff by norm_num [ff]).trans_le gap_ff)
    (by decide +kernel) ?_
  decide +kernel

theorem integral_2 :
    Milli (normCross .rightFast .leftFast .rightSlow) 302 304 := by
  refine cross_interval ((show 0 < ff by norm_num [ff]).trans_le gap_ff)
    (by decide +kernel) ?_
  decide +kernel

theorem integral_3 :
    Milli (normCross .rightFast .leftSlow .rightSlow) 427 432 := by
  refine cross_interval ((show 0 < fs by norm_num [fs]).trans_le gap_fs)
    (by decide +kernel) ?_
  decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.integral_1
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_2
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_3
