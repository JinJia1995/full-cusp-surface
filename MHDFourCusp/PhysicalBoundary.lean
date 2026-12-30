import MHDFourCusp.PlaneBoundary
import MHDFourCusp.PlaneInvariant
import MHDFourCusp.PlaneConstraint

/-!
# The divergence constraint on the whole greatest development

Uniqueness under arbitrary transverse translations removes both transverse
derivatives. The material equation then transports the normal magnetic
component. This argument uses just first derivatives.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open MHD MHD.Divergence Cusp Cusp.FullBoundary Cusp.Cartesian Set

variable {ε η B r : ℝ} {C t a x : Family → ℝ} {T : ℝ → ℝ} {U : PlaneRays.Profile}
  {d : Development (planeProblem ε)}

structure Physical (d : Development (planeProblem ε)) : Prop where
  normal : ∀ p ∈ d.dom, d.sol p (mag 0) = 1
  entropy : ∀ p ∈ d.dom, d.sol p S = Real.log (3/5)
  divergence : ∀ p ∈ d.dom, MaterialPath.physicalDiv d p = 0
  system : ∀ p ∈ d.dom, 0 < time 2 p →
    (∀ k, MHD.physical (d.sol p) (fderiv ℝ d.sol p dt) (Divergence.spatial d.sol p) k = 0) ∧
    (∀ i, D dt (field d.sol (mag i)) p + fluxDiv d.sol i p = 0) ∧ divB d.sol p = 0

theorem physical_of_greatest (hd : Greatest d) : Physical d := by
  have ht := PlaneInvariant.transverse hd
  exact ⟨fun _ => PlaneConstraint.normal_induction d ht,fun _ => PlaneConstraint.entropy d,
    fun _ => PlaneConstraint.constraint d ht,fun _ => PlaneConstraint.physical_system d ht⟩

theorem PlaneBoundary.physical (h : PlaneBoundary ε η B r C T U t a x d) : Physical d :=
  physical_of_greatest h.greatest

end MHDFourCusp.Regional
end
