import MHDFourCusp.TiltedGeometryPaidRowIdentity

/-! Replacing one letter by a clock derivative preserves the word
length. It raises the time count by at most one, at cost 3/10 in
the spacing weight. -/

set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology Set
open Top.LowerMaterial
open scoped ContDiff

theorem geometry_time_slot (Y : Point → Q) (x : Point) (α : Word) (i : Index)
    {N : ℕ} {m T U : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hα : α.length ≤ N) (hi : i ∈ α)
    (hY : ContDiffAt ℝ ∞ Y x) (hYt : Tame N m T U Y x) :
    m ^ (power α + 3/10) * ‖timeMask (jet (α.erase i) (gradient Y) x)‖ ≤ U*T := by
  have hu := Real.rpow_pos_of_pos hm (power α + 3/10)
  rw [mul_comm, ← le_div_iff₀ hu]
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ U*T / m ^ (power α + 3/10))).mpr ?_
  intro j
  cases j with
  | none =>
    rw [timeMask,Pi.single_eq_same,le_div_iff₀ hu,mul_comm,jet_gradient hY,← jet_cons]
    have hlen : (none :: α.erase i).length = α.length := (Recovery.removed hi rfl).1
    have hcnt : (none :: α.erase i).count none ≤ α.count none + 1 := by
      rw [List.count_cons_self]
      exact Nat.succ_le_succ (Recovery.removed hi rfl).2
    exact weaken hm hm₁ (long_le hlen.le hcnt) (norm_nonneg _)
      ((hYt _ (hlen.le.trans hα)).high (by simp))
  | some j =>
    rw [timeMask,Pi.single_eq_of_ne (by simp : some j ≠ none),norm_zero]
    positivity

theorem geometry_remaining_time (A : Point → Grad Q →L[ℝ] Rows) (Y : Point → Q)
    (x : Point) (α : Word) {N : ℕ} {m T U K : ℝ}
    (hm : 0 < m) (hm₁ : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hK : 0 ≤ K)
    (hα : α.length ≤ N)
    (hY : ContDiffAt ℝ ∞ Y x) (hYt : Tame N m T U Y x)
    (hA : ∀ i ∈ α, ‖step i A x‖ ≤ K) :
    m ^ (power α + 3/10) * ‖remainingTime α A Y x‖ ≤ (N : ℝ) * (K * (U*T)) := by
  let u := m ^ (power α + 3/10)
  have hu : 0 ≤ u := Real.rpow_nonneg hm.le _
  unfold remainingTime
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hu).trans ?_
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase (none : Index), (α.count i : ℝ)*(K*(U*T)) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : i ∈ α
      · let v := timeMask (jet (α.erase i) (gradient Y) x)
        have h : u * ‖v‖ ≤ U*T := geometry_time_slot Y x α i hm hm₁ hT hU hα hi hY hYt
        rw [← Nat.cast_smul_eq_nsmul ℝ,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (Nat.cast_nonneg _),mul_left_comm u]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        exact (mul_le_mul_of_nonneg_left (((step i A x).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hA i hi) (norm_nonneg v))) hu).trans
            (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h hK)
      · simp [List.count_eq_zero_of_not_mem hi]
    _ ≤ ∑ i, (α.count i : ℝ)*(K*(U*T)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (α.length : ℝ)*(K*(U*T)) := by rw [← Finset.sum_mul,Recovery.count_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hα) (by positivity)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
