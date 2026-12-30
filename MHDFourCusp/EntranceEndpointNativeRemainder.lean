import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2300000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Chart Eigen)
open scoped ContDiff

theorem normalized_geometry_budget
    (q : Chart) (F : Point → Point) (x : Point) (α : Word) (N : ℕ) (m ε : ℝ)
    (hm : 0 < m) (hJ₀ : 0 ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hα : 0 < α.length) (hN : α.length ≤ N)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x) :
    let wN := jet α (LowerMatrix.normalized ε ∘ state q ∘ F) x
    m ^ power α * (ε * ‖wN - Frame.πH (Fin 2) State wN‖) ≤
      pulledScaledSize q F ε N m x := by
  intro wN
  let z := state q ∘ F
  let w := pulledStateJet q F α x
  have hunit : (LowerMatrix.normalized ε ∘ z) = fun y => (ε⁻¹ • inputUnits ε) (z y) :=
    funext fun y => normalized_inputUnits ε he.ne' (z y)
  have hwN : wN = LowerMatrix.normalized ε w := by
    change jet α (LowerMatrix.normalized ε ∘ z) x = _
    rw [hunit,jet_linear hz (ε⁻¹ • inputUnits ε),← normalized_inputUnits ε he.ne'] <;> rfl
  have h := (pulled_scaled_geometry_and_state q F ε x hm hJ₀ hJ hα hN).1
  have hc : ε * ‖wN - Frame.πH (Fin 2) State wN‖ ≤
      ‖SmallDensity.scaled ε w - Frame.πH (Fin 2) State (SmallDensity.scaled ε w)‖ := by
    have hnorm : ε * ‖wN - Frame.πH (Fin 2) State wN‖ =
        ‖ε • (wN - Frame.πH (Fin 2) State wN)‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    rw [hnorm,hwN,Frame.complement,Frame.complement,Prod.smul_mk,Prod.smul_mk,smul_zero]
    change ‖(ε • w.1, ε • w.2.1, (0 : H))‖ ≤ ‖(w.1,ε • w.2.1,(0 : H))‖
    simp only [Prod.norm_def]
    apply max_le_max _ le_rfl
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he]
    exact mul_le_of_le_one_left (norm_nonneg _) he₁
  exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hm.le _)).trans h

/-- The first derivative of the native source is uniformly bounded
for bounded frozen first gradients. Only the point of the normalized
state (not an entire solution neighborhood) is in the compact set. -/
theorem endpoint_fixed_native_derivative_bound
    (e : Eigen) {K : Set Q} (hK : IsCompact K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) (D₀ : ℝ) (hD : 0 ≤ D₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ξ : Grad Q, ‖ξ‖ ≤ D₀ →
      ‖fderiv ℝ (fun u => forcing e u - operator e u ξ) z‖ ≤ C := by
  have hF : ContinuousOn (fderiv ℝ (forcing e)) K :=
    fun z hz => (((forcing_smooth (hr z hz)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  have hO : ContinuousOn (fderiv ℝ (operator e)) K :=
    fun z hz => (((op_smooth (hr z hz)).fderiv_right (m := ∞) (by simp)).continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hF
  obtain ⟨P,hP⟩ := hK.exists_bound_of_continuousOn (f := fderiv ℝ (operator e)) hO
  refine ⟨max 0 B + D₀*max 0 P, by positivity, ?_⟩
  intro z hz ξ hξ
  let A := ContinuousLinearMap.apply ℝ Rows ξ
  have hA : ‖A‖ ≤ D₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hD fun Z => ?_
    change ‖Z ξ‖ ≤ D₀ * ‖Z‖
    exact (Z.le_opNorm ξ).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
  have h := ((forcing_smooth (hr z hz)).differentiableAt (by simp)).hasFDerivAt
  have ho := ((op_smooth (hr z hz)).differentiableAt (by simp)).hasFDerivAt
  have hp : fderiv ℝ (fun u => forcing e u - operator e u ξ) z =
      fderiv ℝ (forcing e) z - A.comp (fderiv ℝ (operator e) z) :=
    (h.sub (A.hasFDerivAt.comp z ho)).fderiv
  rw [hp]
  exact (norm_sub_le _ _).trans
    (add_le_add ((hB z hz).trans (le_max_right _ _))
      ((A.opNorm_comp_le _).trans (mul_le_mul hA ((hP z hz).trans (le_max_right _ _))
        (norm_nonneg _) hD)))

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.normalized_geometry_budget
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_fixed_native_derivative_bound
