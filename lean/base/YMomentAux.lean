import Indexing
import Equivalence

/-!
# Weighted squares of the transverse pairs

The exchanged value equation estimates one pair (wᵢ,kᵢ) at a time.
We keep V outside that derivative, estimate wᵢ − kᵢ V in the product
norm and sum over the transverse directions only after integration.
-/

namespace Cusp.StripNorm
open MeasureTheory
noncomputable section

def yCost (ι : Type*) [Fintype ι] (M L : ℝ) : ℝ :=
  (Fintype.card ι : ℝ) * (4 * M * L ^ 2)

theorem yCost_nonneg (ι : Type*) [Fintype ι] {M : ℝ} (hM : 1 ≤ M) (L : ℝ) :
    0 ≤ yCost ι M L :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans hM)) (sq_nonneg _))

namespace YMoment

variable {ι Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M μ w L F : ℝ}

theorem pair_sq (hM : 1 ≤ M) {v : E} (hv : ‖v‖ ^ 2 ≤ M) (p : E × ℝ) :
    ‖p.1 - p.2 • v‖ ^ 2 ≤ 4 * M * ‖p‖ ^ 2 := by
  have h₁ : ‖p.1‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have h₂ : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  have hs := (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
    (le_mul_of_one_le_left (sq_nonneg _) hM)
  have hk := (Equivalence.smul_sq hv p.2).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₂ 2) (zero_le_one.trans hM))
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le p.1 (p.2 • v)) 2
  linarith only [hs, hk, ht, sq_nonneg (‖p.1‖ - ‖p.2 • v‖)]

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  (m : Measure Ω) [IsFiniteMeasure m] {J : Ω → ℝ} {V : Ω → E}

/-- Squaring the gain in the first time derivative gives exactly 3/5. -/
theorem pair_bound {p : Ω → E × ℝ} (cJ : Continuous J) (hj : ∀ z, 0 < J z)
    (cV : Continuous V) (cp : Continuous p) (hM : 1 ≤ M) (hv : ∀ z, ‖V z‖ ^ 2 ≤ M)
    (hμ : 0 < μ) (hw : 0 ≤ w) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hp : w * Exchange.size m J p ≤ μ ^ (3/10 : ℝ) * (L * F)) :
    w ^ 2 * (∫ z, J z * ‖(p z).1 - (p z).2 • V z‖ ^ 2 ∂m) ≤
      4 * M * L ^ 2 * μ ^ (3/5 : ℝ) * F ^ 2 := by
  have hm : 0 ≤ 4 * M := mul_nonneg (by norm_num) (zero_le_one.trans hM)
  have hi := Slice.int_sq m cJ (cp.fst.sub (cp.snd.smul cV))
  have hu : (∫ z, J z * ‖(p z).1 - (p z).2 • V z‖ ^ 2 ∂m) ≤
      4 * M * Exchange.size m J p ^ 2 := by
    rw [Exchange.size_sq (Filter.Eventually.of_forall fun z => (hj z).le), ← integral_const_mul]
    refine integral_mono hi ((Slice.int_sq m cJ cp).const_mul _) fun z => ?_
    rw [mul_left_comm (4 * M)]
    exact mul_le_mul_of_nonneg_left (pair_sq hM (hv z) (p z)) (hj z).le
  have hs := (sq_le_sq₀ (mul_nonneg hw (Real.sqrt_nonneg _))
    (mul_nonneg (Real.rpow_pos_of_pos hμ _).le (mul_nonneg hL hF))).mpr hp
  rw [mul_pow, mul_pow, mul_pow, pow_two (μ ^ (3/10 : ℝ)), ← Real.rpow_add hμ,
    show (3/10 : ℝ) + 3/10 = 3/5 by norm_num] at hs
  refine (mul_le_mul_of_nonneg_left hu (sq_nonneg w)).trans ?_
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hs hm).trans_eq (by ring)

variable [Fintype ι] {p : ι → Ω → E × ℝ}

theorem integrable (cJ : Continuous J) (cV : Continuous V) (cp : ∀ i, Continuous (p i)) :
    Integrable (fun z => J z * Equivalence.sq
      (fun i => (p i z).1 - (p i z).2 • V z)) m :=
  Spatial.integrable_slice m (cJ.mul (continuous_finset_sum _ fun i _ =>
    ((cp i).fst.sub ((cp i).snd.smul cV)).norm.pow 2))

theorem integrate (cJ : Continuous J) (hj : ∀ z, 0 < J z)
    (cV : Continuous V) (cp : ∀ i, Continuous (p i)) (hM : 1 ≤ M)
    (hv : ∀ z, ‖V z‖ ^ 2 ≤ M) (hμ : 0 < μ) (hw : 0 ≤ w) (hL : 0 ≤ L) (hF : 0 ≤ F)
    (hp : ∀ i, w * Exchange.size m J (p i) ≤ μ ^ (3/10 : ℝ) * (L * F)) :
    w ^ 2 * (∫ z, J z * Equivalence.sq (fun i => (p i z).1 - (p i z).2 • V z) ∂m) ≤
      yCost ι M L * μ ^ (3/5 : ℝ) * F ^ 2 := by
  let g := fun i z => J z * ‖(p i z).1 - (p i z).2 • V z‖ ^ 2
  have hi (i : ι) : Integrable (g i) m :=
    Slice.int_sq m cJ ((cp i).fst.sub ((cp i).snd.smul cV))
  have he (z : Ω) : J z * Equivalence.sq (fun i => (p i z).1 - (p i z).2 • V z) =
      ∑ i, g i z := Finset.mul_sum _ _ _
  simp only [he]
  rw [integral_finset_sum _ (fun i _ => hi i), Finset.mul_sum]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    pair_bound m cJ hj cV (cp i) hM hv hμ hw hL hF (hp i))
  simpa only [yCost, g, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc] using hs

end YMoment
end
end Cusp.StripNorm
