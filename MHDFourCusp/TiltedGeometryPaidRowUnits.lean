import MHDFourCusp.TiltedRowIdentity
import MHDFourCusp.EntranceEndpointAllForcingUnits

/-! The scalar output rows carry one fewer factor of the amplitude
than the vector rows. Multiplying just those entries by ε recovers
the normalized operator on all three blocks simultaneously. -/

set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open scoped ContDiff

theorem scaleRows_compose (a b c d : ℝ) (r : Rows) :
    scaleRows a b (scaleRows c d r) = scaleRows (a*c) (b*d) r := by
  rcases r with ⟨j,⟨v,u,k⟩,w,y,l⟩
  simp [scaleRows,scaleBlock,smul_smul,mul_assoc]

theorem scaleRows_diagonal (a : ℝ) (r : Rows) : scaleRows a a r = a • r := by
  rcases r with ⟨j,⟨v,u,k⟩,w,y,l⟩
  rfl

theorem scaleRows_recover (ε : ℝ) (he : ε ≠ 0) (r : Rows) :
    scaleRows 1 ε⁻¹ (scaleRows 1 ε r) = r := by
  rw [scaleRows_compose,one_mul,inv_mul_cancel₀ he,scaleRows_diagonal,one_smul]

theorem geometry_operator_units (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) (ξ : Grad Q) :
    scaleRows 1 ε (operator (e.scaled ε) (SmallFrozen.scaleQ ε z) ξ) =
      operator e z (gradientUnits ε ξ) := by
  rw [central_covariance e z ε he hr,map_add,scaleRows_compose,scaleRows_compose,
    one_mul,one_mul,mul_one,mul_inv_cancel₀ he,scaleRows_diagonal,scaleRows_diagonal,
    one_smul,gradientUnits_central]
  simp only [centralInput,map_add,map_smul]

theorem geometry_tilted_units (e : Eigen) (p : InterceptParam) (ε : ℝ)
    (he : ε ≠ 0) (hr : (symbols e).RegularAt p.1) (ξ : Grad Q) :
    scaleRows 1 ε (tiltedCoeff (e.scaled ε) (physicalIntercept ε p) ξ) =
      tiltedCoeff e p (gradientUnits ε ξ) := by
  simp only [ContinuousLinearMap.comp_apply,tiltedCoeff,physicalIntercept]
  rw [geometry_operator_units e p.1 ε he hr,mask_units]

theorem geometry_forcing_units (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) :
    scaleRows 1 ε (forcing (e.scaled ε) (SmallFrozen.scaleQ ε z)) =
      (ε*ε) • forcing e z := by
  rw [endpoint_forcing_all_units e z ε he hr,scaleRows_compose,one_mul,scaleRows_diagonal]

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
