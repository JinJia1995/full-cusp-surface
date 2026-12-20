import AllMeasure
import LowerNorm

/-!
# Recovering the lower order vector Q from the principal rows

The normal row and the compatibility rows determine the first part of Q.
Reconstruct these rows in the fixed output basis. The derivative of the
coefficients in the label direction multiplies the original word, so
it can be estimated separately using the input mass.
-/

namespace Cusp.StripNorm
open Column Frame Frozen LocalOperator MeasureTheory
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : ℝ}

def coreRowCost (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (L : ℝ) : ℝ :=
  2 * (1 + (Fintype.card ι : ℝ) * L) ^ 2 * ∑ i, ‖outVec ι E i‖ ^ 2

theorem coreRowCost_nonneg (ι E : Type*) [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (L : ℝ) :
    0 ≤ coreRowCost ι E L :=
  mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def coreChangeCost (ι : Type*) [Fintype ι] (L : ℝ) : ℝ :=
  2 * changeCost ι L ^ 2

theorem coreChangeCost_nonneg (ι : Type*) [Fintype ι] (L : ℝ) :
    0 ≤ coreChangeCost ι L := mul_nonneg (by norm_num) (sq_nonneg _)

theorem core_vector {c : Coeff ι E} {A B : LocalEnergy.Form E} {δ : Dir ι → Change ι E}
    (hL : 1 ≤ L) (h : LowerBounds c A B δ L) (w : Q ι E) (r : Errors ι E) :
    ‖c.Q r (column w) δ‖ ^ 2 ≤
      coreRowCost ι E L * (∑ i, ‖coord i (rawMain r)‖ ^ 2) + coreChangeCost ι L * ‖w‖ ^ 2 := by
  have hv : ‖r.v‖ ≤ 1 * ‖rawMain r‖ := by rw [one_mul]; exact norm_fst_le (rawMain r)
  have hc (i : ι) : ‖c.C i (r.compat i)‖ ≤ L * ‖rawMain r‖ := by
    have hs : ‖r.compat i‖ ≤ ‖rawMain r‖ := (norm_le_pi_norm r.compat i).trans
      ((norm_fst_le (rawMain r).2).trans (norm_snd_le (rawMain r)))
    exact ((c.C i).le_opNorm _).trans (mul_le_mul (h.shift i) hs
      (norm_nonneg _) (zero_le_one.trans hL))
  have hr := add_bound hv (sum_bound hc)
  have hd := (h.columns w le_rfl).2.2 .a
  have hu := (norm_add_le _ _).trans (add_le_add hr hd)
  have step (a b : ℝ) : (a + b)^2 ≤ 2*a^2 + 2*b^2 := by
    linarith only [sq_nonneg (a-b)]
  refine (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans ((step _ _).trans ?_)
  rw [mul_pow, mul_pow, coreRowCost, coreChangeCost, mul_assoc (2 * _ ^ 2), ← mul_assoc,
    ← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (output_square _) (by positivity)) le_rfl

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω]

/-- Square each coordinate estimate with the same spatial density as
the target. No lower bound on this density is needed. -/
theorem core_vector_integral (m : Measure Ω) [IsFiniteMeasure m]
    {J : Ω → ℝ} (hJ : Continuous J) (hp : ∀ z, 0 ≤ J z)
    {u : Ω → E} {v : Ω → Q ι E} {g : OutIndex ι E → Ω → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hg : ∀ i, Continuous (g i))
    {w F : ℝ} (hw : 0 ≤ w) (R : OutIndex ι E → ℝ)
    (hb : ∀ i, w * Exchange.size m J (g i) ≤ R i * F)
    (he : ∀ z, ‖u z‖ ^ 2 ≤ coreRowCost ι E L * (∑ i, ‖g i z‖ ^ 2) +
      coreChangeCost ι L * ‖v z‖ ^ 2) :
    w ^ 2 * (∫ z, J z * ‖u z‖ ^ 2 ∂m) ≤
      coreRowCost ι E L * (∑ i, R i ^ 2) * F ^ 2 +
      coreChangeCost ι L * (w ^ 2 * (∫ z, J z * ‖v z‖ ^ 2 ∂m)) := by
  have hi (i : OutIndex ι E) := Slice.int_sq m hJ (hg i)
  have hr (i : OutIndex ι E) : w ^ 2 * (∫ z, J z * ‖g i z‖ ^ 2 ∂m) ≤ R i ^ 2 * F ^ 2 := by
    rw [← Exchange.size_sq (Filter.Eventually.of_forall hp), ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hw (Real.sqrt_nonneg _)) (hb i) 2
  have ha := (integrable_finset_sum Finset.univ (fun i _ => hi i)).const_mul (coreRowCost ι E L)
  have hd := (Slice.int_sq m hJ hv).const_mul (coreChangeCost ι L)
  have ht := integral_mono (Slice.int_sq m hJ hu) (ha.add hd) (fun z => by
    have h := mul_le_mul_of_nonneg_left (he z) (hp z)
    rw [mul_add, mul_left_comm (J z) (coreRowCost ι E L), Finset.mul_sum,
      mul_left_comm (J z) (coreChangeCost ι L)] at h
    exact h)
  simp only [Pi.add_apply] at ht
  rw [integral_add ha hd, integral_const_mul, integral_const_mul,
    integral_finset_sum _ (fun i _ => hi i)] at ht
  refine (mul_le_mul_of_nonneg_left ht (sq_nonneg w)).trans ?_
  rw [mul_add, mul_left_comm (w^2) (coreRowCost ι E L), mul_left_comm (w^2) (coreChangeCost ι L),
    mul_assoc (coreRowCost ι E L), Finset.mul_sum, Finset.sum_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hr i)
    (coreRowCost_nonneg ι E L)) le_rfl

end
end Cusp.StripNorm
