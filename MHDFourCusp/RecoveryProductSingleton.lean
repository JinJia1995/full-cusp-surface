import MHDFourCusp.RecoveryProductShift
import Singleton

/-!
# Singleton terms in the fine rows

For a spatial hit differentiate the exact factorization at unit
spacing. Both terms supply √J. For a time hit we use the improvement
in the weight already proved for its remaining derivative array.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart)

variable {q : Chart} {N : ℕ} {m U P : ℝ} {x : Point} {α : Word} {i : Index}

theorem fine_norm (v : Rows) : ‖fine v‖ ≤ ‖v‖ :=
  (norm_fst_le v.2).trans (norm_snd_le v)

theorem fine_apply {A : Grad Q →L[ℝ] Rows} (ha : ‖A‖ ≤ P) (ξ : Grad Q) :
    ‖fine (A ξ)‖ ≤ P * ‖ξ‖ :=
  (fine_norm _).trans ((A.le_opNorm ξ).trans (mul_le_mul_of_nonneg_right ha (norm_nonneg _)))

def singleCost (U P : ℝ) := P + (U * P + P)

namespace Data
variable (h : Data q N m U x) (c : Coefficients q N m P x)
include h c

theorem spatial_hit (hn : 1 ≤ N) (hi : i ≠ none) (ξ : Grad Q)
    (ha : ξ normalIndex = 0) (hg : ∀ k, (ξ k).2.1 = 0) :
    ‖fine (step i (operator q.e ∘ state q) x ξ)‖ ≤
      (U * P + P) * (Real.sqrt (q.J x) * ‖ξ‖) := by
  rw [spacing_derivative h.smooth i ξ ha hg]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg h.smooth.valid.positive.le]
  have hu : ‖unitOp q.e (state q x)‖ ≤ P := c.unit.value
  have h₁ := mul_le_mul (h.slope i hi) (fine_apply hu ξ) (norm_nonneg _)
    (mul_nonneg h.nonneg (Real.sqrt_nonneg _))
  have h₂ := mul_le_mul (Singleton.spacing_le_root h.smooth.valid.positive.le h.upper)
    (fine_apply (c.unit.first hn i) ξ) (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem shifted_hit (hn : 1 ≤ N) (ha : α.length = N) (hi : i ∈ α)
    (hp : 1 ≤ power α) :
    m ^ (power α + 3/10) *
      ‖fine (step i (operator q.e ∘ state q) x (statePart q α i x))‖ ≤
      (U * P + P) * size q N m x := by
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  by_cases ht : i = none
  · subst i
    refine (mul_le_mul_of_nonneg_left (fine_apply (c.op.first hn none) _) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (le_add_of_nonneg_left (mul_nonneg h.nonneg c.pos))
      (h.time_bound ha hi hp) (mul_nonneg hw (norm_nonneg _))
      (add_nonneg (mul_nonneg h.nonneg c.pos) c.pos)
  · refine (mul_le_mul_of_nonneg_left (h.spatial_hit c hn ht (statePart q α i x)
      (slot_zero ..) (fun _ => rfl)) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (h.space_bound ha hi)
      (add_nonneg (mul_nonneg h.nonneg c.pos) c.pos)

theorem singleton_hit (hn : 1 ≤ N) (ha : α.length = N) (hi : i ∈ α)
    (hp : 1 ≤ power α) :
    m ^ (power α + 3/10) *
      ‖fine (step i (operator q.e ∘ state q) x (retained q α i x))‖ ≤
      singleCost U P * size q N m x := by
  have he : retained q α i x = basePart q α i x + statePart q α i x :=
    (sub_add_cancel _ _).symm
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  rw [he,map_add,map_add,singleCost,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hw).trans ?_
  rw [mul_add]
  refine add_le_add ?_ (h.shifted_hit c hn ha hi hp)
  refine (mul_le_mul_of_nonneg_left (fine_apply (c.op.first hn i) _) hw).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h.base_bound ha hi) c.pos

theorem retained_bound (hn : 1 ≤ N) (ha : α.length = N) (hp : 1 ≤ power α) :
    m ^ (power α + 3/10) * ‖fine (retainedHits q α x)‖ ≤
      (N:ℝ) * singleCost U P * size q N m x := by
  have hw := (Real.rpow_pos_of_pos h.pos (power α + 3/10)).le
  simp only [retainedHits,map_sum,map_nsmul]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [show (N:ℝ) = α.length by rw [ha], ← count_sum, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (mul_le_mul_of_nonneg_left norm_nsmul_le hw).trans ?_
  by_cases hi : i ∈ α
  · rw [mul_left_comm,mul_assoc (α.count i:ℝ)]
    exact mul_le_mul_of_nonneg_left (h.singleton_hit c hn ha hi hp) (Nat.cast_nonneg _)
  · simp [List.count_eq_zero_of_not_mem hi]

end Data
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
