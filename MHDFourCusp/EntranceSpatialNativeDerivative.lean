import MHDFourCusp.EntranceSpatialNormalBudget
import MHDFourCusp.EntranceSpatialOffTime
import MHDFourCusp.EntranceEndpointClockSplit

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2100000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen)
open scoped ContDiff

/-- Differentiate the actual native spatial coefficient before
testing, in coordinates normalized only in the two residual slots.
Both tests are frozen at the point. -/
theorem entrance_native_operator_derivative_test
    (q : Chart) (e : Eigen) (F : Point → Point) (x : Point) (i : Index) (ε : ℝ)
    (out un : Rows →L[ℝ] TestBlock)
    (hGeom : ∀ v, out (scaleRows ε 1 v) = ε • un v)
    (hState : ∀ v, out (scaleRows 1 ε⁻¹ v) = un v)
    (ξ : Grad Q) (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (LowerMatrix.normalized ε (state q (F y)))) :
    let z := state q ∘ F
    let zN := LowerMatrix.normalized ε ∘ z
    out (step i (operator q.e ∘ z) x ξ) =
      un (step i (operator e ∘ zN) x (gradientUnits ε ξ)) := by
  intro z zN
  let O := operator q.e ∘ z
  let ON := operator e ∘ zN
  let ξN := gradientUnits ε ξ
  let E := ContinuousLinearMap.apply ℝ Rows ξ
  let EN := ContinuousLinearMap.apply ℝ Rows ξN
  let T := (ContinuousLinearMap.compL ℝ (Grad Q →L[ℝ] Rows) Rows TestBlock out) E
  let TN := (ContinuousLinearMap.compL ℝ (Grad Q →L[ℝ] Rows) Rows TestBlock un) EN
  have hzN : ContDiffAt ℝ ∞ zN x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hscale (y : Point) : SmallFrozen.scaleQ ε (zN y) = z y := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε (z y)) = z y
    cases z y
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  have hReg : (symbols q.e).RegularAt (z x) := by
    rw [heq,← hscale x]
    exact SmallFrozen.regular_scale hr.self_of_nhds ε
  have hO : ContDiffAt ℝ ∞ O x := (op_smooth hReg).comp x hz
  have hON : ContDiffAt ℝ ∞ ON x := (op_smooth hr.self_of_nhds).comp x hzN
  have hEq : (fun y => T (O y)) =ᶠ[𝓝 x] fun y => TN (ON y) := by
    filter_upwards [hr] with y hy
    change out (operator q.e (z y) ξ) = un (operator e (zN y) ξN)
    rw [heq,← hscale y,central_covariance e (zN y) ε he hy,map_add,hGeom,hState]
    simp only [ξN,gradientUnits_central,centralInput,map_add,map_smul]
  have hh := (jet_congr hEq [i]).self_of_nhds
  rw [jet_linear hO T [i],jet_linear hON TN [i],jet_cons,jet_cons] at hh
  exact hh

theorem entrance_spatial_normal_array_units (ε : ℝ) (w : Q) :
    ‖gradientUnits ε (Pi.single normalIndex w)‖ ≤ ‖inputUnits ε w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [gradientUnits_apply]
  by_cases hi : i = normalIndex
  · subst i
    rw [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hi,map_zero,norm_zero]
    exact norm_nonneg _

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_native_operator_derivative_test
