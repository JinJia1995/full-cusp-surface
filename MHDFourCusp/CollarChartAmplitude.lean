import MHDFourCusp.CollarChartPullback
import MHDFourCusp.PressureEigenScale

/-! In the physical pullback, the inverse amplitude in the pressure
row cancels exactly against the amplitude in every differentiated
physical state. The right eigenvector contributes a positive power. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Cusp Filter Topology
open Divergence (Point Field)
open scoped ContDiff Topology

def normalizedState (ε : ℝ) (f : Field) : Field := fun p => ε⁻¹ • (f p-rest)

theorem D_normalizedState {f : Field} {p : Point} {ε : ℝ}
    (hf : DifferentiableAt ℝ f p) (a : Point) :
    D a (normalizedState ε f) p = ε⁻¹ • D a f p := by
  have h := ((hf.hasFDerivAt.sub_const rest).const_smul ε⁻¹).fderiv
  exact DFunLike.congr_fun h a

theorem normalLabel_scaled {g : Chart} {p : Point} {e₀ : Eigen} {ε : ℝ}
    (hg : g.e = e₀.scaled ε) (hu : DifferentiableAt ℝ g.u p) :
    g.normalLabel p = e₀.ℓ (D db (normalizedState ε g.u) p) := by
  rw [D_normalizedState hu,normalLabel,hg]
  change ε⁻¹ * e₀.ℓ (D db g.u p) = e₀.ℓ (ε⁻¹ • D db g.u p)
  rw [map_smul,smul_eq_mul]

theorem graphSlope_scaled {g : Chart} {p : Point} {e₀ : Eigen} {ε : ℝ}
    (hg : g.e = e₀.scaled ε) (hu : DifferentiableAt ℝ g.u p) (a : Point) :
    g.graphSlope a p =
      (label a-e₀.ℓ (D a (normalizedState ε g.u) p))/e₀.ℓ (D db (normalizedState ε g.u) p) := by
  unfold graphSlope
  rw [normalLabel_scaled hg hu,D_normalizedState hu,hg]
  congr 1
  change label a-ε⁻¹ * e₀.ℓ (D a g.u p) = _
  rw [D_normalizedState hu a,map_smul,smul_eq_mul]

theorem physical_normalized_deriv {f : Field} {p : Point} {ε : ℝ}
    (he : ε ≠ 0) (hf : DifferentiableAt ℝ f p) (a : Point) :
    D a f p = ε • D a (normalizedState ε f) p := by
  rw [D_normalizedState hf,smul_inv_smul₀ he]

end MHDFourCusp.MHD.PressureRows.Chart
end
#print axioms MHDFourCusp.MHD.PressureRows.Chart.normalLabel_scaled
#print axioms MHDFourCusp.MHD.PressureRows.Chart.graphSlope_scaled
