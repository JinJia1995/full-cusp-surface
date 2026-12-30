import MHDFourCusp.TiltedPrimalPaidScale
import MHDFourCusp.TiltedInteriorStateTame

/-! The compact composition bound is taken for the unscaled symbol.
Only one inverse amplitude is needed for the physical value pair. -/

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart Eigen)
open scoped ContDiff

theorem primal_composition (e : Eigen) (K : Set Q) (N : ℕ) (U : ℝ)
    (hK : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) (hU : 1 ≤ U) :
    ∃ C : ℝ, 0 ≤ C ∧ Composition N N K U C (ValueRate.rhs (symbols e)) :=
  composition N N hK (zero_le_one.trans hU) (fun z hz => ValueRate.rhs_smooth (hr z hz))

theorem primal_native_rate (q : Chart) (F : Point → Point) (x : Point)
    (e : Eigen) (K : Set Q) (N : ℕ) (m ε U C : ℝ)
    (hm : 0 < m) (hmin : m ≤ q.J (F x)) (hJ : q.J (F x) ≤ 1)
    (he : 0 < ε) (he₁ : ε ≤ 1) (hU : 1 ≤ U) (hqe : q.e = e.scaled ε)
    (hz : ContDiffAt ℝ ∞ (state q ∘ F) x)
    (hk : LowerMatrix.normalized ε (state q (F x)) ∈ K)
    (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hC : Composition N N K U C (ValueRate.rhs (symbols e)))
    (hLow : ∀ β : Word, β.length ≤ N → 2*β.length ≤ N+1 →
      m ^ low β * ‖jet β (LowerMatrix.normalized ε ∘ state q ∘ F) x‖ ≤ U) :
    ContDiffAt ℝ ∞ (nativeRhs q ∘ F) x ∧
    ∀ β : Word, 0 < β.length → β.length ≤ N →
      m ^ power β * (Real.sqrt (q.J (F x)) * ‖jet β (nativeRhs q ∘ F) x‖) ≤
        C / ε * pulledScaledSize q F ε N m x := by
  let z := LowerMatrix.normalized ε ∘ state q ∘ F
  let R := ValueRate.rhs (symbols e) ∘ z
  let r := Real.sqrt (q.J (F x))
  let S := pulledScaledSize q F ε N m x
  have hj := hm.trans_le hmin
  have hp : 0 < r := Real.sqrt_pos_of_pos hj
  have hs : 0 ≤ S := Real.sqrt_nonneg _
  have hn : ContDiffAt ℝ ∞ z x := (LowerMatrix.normalized_smooth ε).contDiffAt.comp x hz
  have hR : ContDiffAt ℝ ∞ R x := (ValueRate.rhs_smooth (hr (z x) hk)).comp x hn
  have hT := normalized_state_tame q F x N m ε U hm hmin hJ he he₁ hU hz hLow
  rw [primal_native_normalized q F e ε he.ne' hqe]
  refine ⟨(primalPairScale ε).contDiff.contDiffAt.comp x hR,?_⟩
  intro β hβ hnβ
  have hb := (hC hm (hmin.trans hJ) (div_nonneg hs (mul_nonneg he.le hp.le))
    hn hk hT β hnβ hnβ).high hβ
  change m ^ power β * (r * ‖jet β (fun y => primalPairScale ε (R y)) x‖) ≤ C / ε * S
  rw [jet_linear hR (primalPairScale ε)]
  calc
    _ ≤ m ^ power β * (r * ‖jet β R x‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (primal_pair_contraction ε he.le he₁ _) hp.le) (Real.rpow_nonneg hm.le _)
    _ = r * (m ^ power β * ‖jet β R x‖) := by ring
    _ ≤ r * (C * (S / (ε * r))) := mul_le_mul_of_nonneg_left hb hp.le
    _ = C / ε * S := by field_simp <;> ring

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
