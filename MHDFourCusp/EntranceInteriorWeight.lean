import MHDFourCusp.EntranceInteriorNormalized

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open scoped ContDiff

theorem weak_strong_pair_shift {m J r s X Y U V : ℝ} (hm : 0 < m) (hmin : m ≤ J)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hU : 0 ≤ U)
    (hx : m ^ r * (Real.sqrt J * X) ≤ U) (hy : m ^ (r-s) * Y ≤ V) :
    m ^ (2*r) * (X*Y) ≤ m ^ (s-1/2) * (U*V) := by
  let Y₀ := m^(-s) * Y
  have hy₀ : m^r * Y₀ ≤ V := by
    dsimp only [Y₀]
    rw [← mul_assoc, ← Real.rpow_add hm, ← sub_eq_add_neg]
    exact hy
  have hp := weak_strong_pair hm hmin hX (mul_nonneg (Real.rpow_nonneg hm.le _) hY) hU hx hy₀
  have hCancel : m^s * m^(-s) = (1:ℝ) := by
    rw [← Real.rpow_add hm,add_neg_cancel,Real.rpow_zero]
  calc
    _ = m^s * (m^(2*r) * (X*Y₀)) := by
      dsimp [Y₀]
      calc
        _ = (m^s * m^(-s)) * (m^(2*r) * (X*Y)) := by rw [hCancel,one_mul]
        _ = _ := by ring
    _ ≤ m^s * (m^(-(1/2 : ℝ)) * (U*V)) := mul_le_mul_of_nonneg_left hp (Real.rpow_nonneg hm.le _)
    _ = _ := by rw [← mul_assoc, ← Real.rpow_add hm, ← sub_eq_add_neg]

/-- Pair the uniform finite-order normalized interior bound with a
weak tested column. The three-fifths degree saving exceeds the
half-spacing cost of the test by one tenth. -/
theorem normalized_interior_pairing (e : PressureRows.Eigen)
    (θ : Point → InterceptParam) (x : Point) (α : Word)
    (m J ε U V T Z C : ℝ) (N : ℕ)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hmin : m ≤ J) (he : 0 ≤ ε)
    (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C) (hV : 0 ≤ V) (hZ : 0 ≤ Z)
    (hθ : ContDiffAt ℝ ∞ θ x)
    (hθt : Tame N m T U θ x)
    (hO : Tame N m T C (tiltedCoeff e ∘ θ) x)
    (hα : α.length ≤ N) (hp : 1 ≤ power α)
    (hz : m ^ power α * (Real.sqrt J * Z) ≤ V) :
    let Y := fun y => ε • (θ y).1
    m ^ (2*power α) * (Z * ‖interior 2 α (tiltedCoeff e ∘ θ) (gradient Y) x‖) ≤
      m ^ (1/10 : ℝ) * (V * ((2:ℝ)^N * (C * (ε * U)) * T)) := by
  intro Y
  let L : InterceptParam →L[ℝ] Q := ε • ContinuousLinearMap.fst ℝ Q (ℝ × (Fin 2 → ℝ))
  have hY : ContDiffAt ℝ ∞ Y x := L.contDiff.contDiffAt.comp x hθ
  have hYt : Tame N m T (ε*U) Y x := by
    intro β hβ
    have ht := hθt β hβ
    have hj : ‖jet β Y x‖ ≤ ε * ‖jet β θ x‖ := by
      change ‖jet β (fun y => L (θ y)) x‖ ≤ _
      rw [jet_linear hθ L]
      change ‖ε • (jet β θ x).1‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg he]
      exact mul_le_mul_of_nonneg_left (norm_fst_le _) he
    constructor
    · intro hi
      calc
        _ ≤ m ^ low β * (ε * ‖jet β θ x‖) := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm.le _)
        _ = ε * (m ^ low β * ‖jet β θ x‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (ht.sup hi) he
    · intro hi
      calc
        _ ≤ m ^ power β * (ε * ‖jet β θ x‖) := mul_le_mul_of_nonneg_left hj (Real.rpow_nonneg hm.le _)
        _ = ε * (m ^ power β * ‖jet β θ x‖) := by ring
        _ ≤ ε*(U*T) := mul_le_mul_of_nonneg_left (ht.high hi) he
        _ = _ := by ring
  have h := interior_bound hm hm₁ hT (mul_nonneg he hU) hC hY hYt hO hα hp
  simpa only [show (3/5 : ℝ)-1/2 = 1/10 by norm_num] using
    weak_strong_pair_shift hm hmin hZ (norm_nonneg _) hV hz h

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.normalized_interior_pairing
