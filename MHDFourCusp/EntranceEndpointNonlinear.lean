import MHDFourCusp.EntranceEndpointNativeUnits
import MHDFourCusp.TiltedInteriorStateTame

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open scoped ContDiff

/-- A compact bound for the nonlinear native endpoint, uniform over
the fixed normalized first gradient. The two smooth compositions
are those of the original MHD forcing and operator. -/
theorem endpoint_native_nonlinear_uniform
    (e : Eigen) (N : ℕ) (U D₀ : ℝ) {K : Set Q}
    (hK : IsCompact K) (hU : 0 ≤ U) (hD : 0 ≤ D₀)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Y : Point → Q) (x : Point) (ξ : Grad Q) (α : Word) (m T : ℝ),
      0 < m → m ≤ 1 → 0 ≤ T → ContDiffAt ℝ ∞ Y x → Y x ∈ K →
      Tame N m T U Y x → ‖ξ‖ ≤ D₀ → α.length ≤ N → 1 ≤ power α →
      let E := fun z => forcing e z - operator e z ξ
      m ^ (power α-3/5) * ‖nonlinear α E Y x‖ ≤ C*T := by
  obtain ⟨B,hB,hB₁⟩ := composition N N hK hU
    (f := fderiv ℝ (forcing e))
    (fun z hz => ((forcing_smooth (hr z hz)).fderiv_right (m := ∞) (by simp)))
  obtain ⟨P,hP,hP₁⟩ := composition N N hK hU
    (f := fderiv ℝ (operator e))
    (fun z hz => ((op_smooth (hr z hz)).fderiv_right (m := ∞) (by simp)))
  let H := B + D₀*P
  have hH : 0 ≤ H := add_nonneg hB (mul_nonneg hD hP)
  have hC : 0 ≤ (2:ℝ)^N * (H*U) := by positivity
  refine ⟨_,hC,?_⟩
  intro Y x ξ α m T hm hm₁ hT hY hYK hYt hξ hα hpower E
  let A := ContinuousLinearMap.apply ℝ Rows ξ
  let F := fderiv ℝ (forcing e) ∘ Y
  let O := fderiv ℝ (operator e) ∘ Y
  let L := (ContinuousLinearMap.compL ℝ Q (Grad Q →L[ℝ] Rows) Rows) A
  have hAn : ‖A‖ ≤ D₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hD fun Z => ?_
    change ‖Z ξ‖ ≤ D₀*‖Z‖
    exact (Z.le_opNorm ξ).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hξ (norm_nonneg _))
  have hLn : ‖L‖ ≤ D₀ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hD fun Z => ?_
    change ‖A.comp Z‖ ≤ D₀*‖Z‖
    exact (A.opNorm_comp_le Z).trans (mul_le_mul_of_nonneg_right hAn (norm_nonneg _))
  have hF : ContDiffAt ℝ ∞ F x :=
    ((forcing_smooth (hr _ hYK)).fderiv_right (m := ∞) (by simp)).comp x hY
  have hO : ContDiffAt ℝ ∞ O x :=
    ((op_smooth (hr _ hYK)).fderiv_right (m := ∞) (by simp)).comp x hY
  have hEq : (fderiv ℝ E ∘ Y) =ᶠ[𝓝 x] (fun y => F y - L (O y)) := by
    -- Smoothness near the point supplies the regularity needed to
    -- differentiate the two summands, independently of the compact range.
    have hFr : ∀ᶠ y in 𝓝 (Y x), ContDiffAt ℝ 1 (forcing e) y :=
      ((forcing_smooth (hr _ hYK)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by decide)
    have hOr : ∀ᶠ y in 𝓝 (Y x), ContDiffAt ℝ 1 (operator e) y :=
      ((op_smooth (hr _ hYK)).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)).eventually (by decide)
    filter_upwards [hY.continuousAt.tendsto.eventually hFr,hY.continuousAt.tendsto.eventually hOr] with y hy hz
    have hy' : DifferentiableAt ℝ (forcing e) (Y y) := hy.differentiableAt (by simp)
    have hz' : DifferentiableAt ℝ (operator e) (Y y) := hz.differentiableAt (by simp)
    change fderiv ℝ E (Y y) = _
    exact (hy'.hasFDerivAt.sub (A.hasFDerivAt.comp (Y y) hz'.hasFDerivAt)).fderiv
  have hjet (β : Word) : jet β (fderiv ℝ E ∘ Y) x = jet β F x - L (jet β O x) := by
    rw [(jet_congr hEq β).self_of_nhds]
    let W := -L
    have hW : (fun y => F y - L (O y)) = (fun y => F y + W (O y)) := by
      funext y
      simp [W,sub_eq_add_neg]
    rw [hW]
    change jet β (fun y => F y + (W ∘ O) y) x = _
    rw [jet_add hF (W.contDiff.contDiffAt.comp x hO)]
    have hwj : jet β (W ∘ O) x = W (jet β O x) := jet_linear hO W β
    rw [hwj]
    simp [W,sub_eq_add_neg]
  have hTame : Tame N m T H (fderiv ℝ E ∘ Y) x := by
    intro β hβ
    have hf := hB₁ hm hm₁ hT hY hYK hYt β hβ hβ
    have ho := hP₁ hm hm₁ hT hY hYK hYt β hβ hβ
    have hn : ‖jet β (fderiv ℝ E ∘ Y) x‖ ≤ ‖jet β F x‖ + D₀*‖jet β O x‖ := by
      rw [hjet]
      exact (norm_sub_le _ _).trans (add_le_add_left
        ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hLn (norm_nonneg _))) _)
    constructor
    · intro hβ'
      calc
        _ ≤ m ^ low β * (‖jet β F x‖ + D₀*‖jet β O x‖) := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hm.le _)
        _ = m ^ low β * ‖jet β F x‖ + D₀*(m ^ low β * ‖jet β O x‖) := by ring
        _ ≤ B+D₀*P := add_le_add (hf.sup hβ') (mul_le_mul_of_nonneg_left (ho.sup hβ') hD)
    · intro hβ'
      calc
        _ ≤ m ^ power β * (‖jet β F x‖ + D₀*‖jet β O x‖) := mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hm.le _)
        _ = m ^ power β * ‖jet β F x‖ + D₀*(m ^ power β * ‖jet β O x‖) := by ring
        _ ≤ B*T+D₀*(P*T) := add_le_add (hf.high hβ') (mul_le_mul_of_nonneg_left (ho.high hβ') hD)
        _ = _ := by dsimp [H]; ring
  exact nonlinear_bound hm hm₁ hT hU hH hYt hTame hα hpower

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_native_nonlinear_uniform
