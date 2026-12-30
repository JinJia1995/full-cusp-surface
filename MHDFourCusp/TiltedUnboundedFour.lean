import MHDFourCusp.TiltedCollarFour
import MHDFourCusp.TiltedRestart27High

/-!
# Four families for smooth periodic perturbations on the whole cylinder

The input perturbations still obey the quantitative Sobolev bound and
the divergence constraint in `supported`. No longitudinal cut-off is
imposed on these data. There is a single greatest development before
either the family or the transverse point is chosen.
-/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
open MHD MHD.CartesianEnergy Cusp
open scoped ContDiff

theorem supported_unbounded :
    supported (fun ξ => ContDiff ℝ ∞ ξ ∧ GraphStep.Periods ξ) :=
  supported_of_orders _ unbounded_from_data

end MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup
end
#print axioms MHDFourCusp.Terminal.EntranceCell.OrderChoice.Setup.supported_unbounded
