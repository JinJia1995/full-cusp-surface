import Frame
import Singleton
import Embedding

/-!
# Spatial derivatives of the spacing in the time row

This is the first bound in (Q) of Section 10. Each spatial derivative
falling on J replaces one letter in the word by the time letter. Its
factor √J pays for the density of the state integral. The only cost is
therefore the ratio of two derivative weights. Counting the letters before
summing keeps the constant independent of the number of directions.
-/

namespace Cusp.SpatialHits

open MeasureTheory Slice
open scoped ContDiff
noncomputable section

variable {κ ι D E Ω T : Type*}

section Count

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] [NormedAddCommGroup E]

/-- A sum in which each summand is repeated c(i) times. The finite
Cauchy–Schwarz inequality uses these same multiplicities in both sums.
In particular no factor is lost for a zero count or the empty sum. -/
theorem counted_sum (S : Finset κ) (c : κ → ℕ) (f : κ → Ω → E)
    {w B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) (hf : ∀ i ∈ S, Continuous (f i))
    (hb : ∀ i ∈ S, w * Exchange.size m 1 (f i) ≤ B) :
    w * Exchange.size m 1 (fun z => -∑ i ∈ S, c i • f i z) ≤
      (∑ i ∈ S, (c i : ℝ)) * B := by
  let n := ∑ i ∈ S, (c i : ℝ)
  let g := fun z => -∑ i ∈ S, c i • f i z
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have cg : Continuous g :=
    (continuous_finset_sum S fun i hi => (hf i hi).const_smul (c i)).neg
  have sq (v : Ω → E) : Exchange.size m 1 v ^ 2 = ∫ z, ‖v z‖ ^ 2 ∂m := by
    simpa only [one_mul] using Exchange.size_sq (m := m) (J := fun _ => 1)
      (Filter.Eventually.of_forall fun _ => zero_le_one) v
  have hg (z : Ω) : ‖g z‖ ^ 2 ≤ n * ∑ i ∈ S, (c i : ℝ) * ‖f i z‖ ^ 2 := by
    have hnorm : ‖g z‖ ≤ ∑ i ∈ S, (c i : ℝ) * ‖f i z‖ := by
      rw [show g z = -∑ i ∈ S, c i • f i z from rfl, norm_neg]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_nsmul_le)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    exact Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
      (f := fun i => (c i : ℝ)) (g := fun i => (c i : ℝ) * ‖f i z‖ ^ 2)
      (fun _ _ => Nat.cast_nonneg _) (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
      (fun _ _ => by ring)
  have hi (i : κ) (hi : i ∈ S) : Integrable (fun z => (c i : ℝ) * ‖f i z‖ ^ 2) m :=
    (Spatial.integrable_slice m ((hf i hi).norm.pow 2)).const_mul _
  have he : Exchange.size m 1 g ^ 2 ≤
      n * ∑ i ∈ S, (c i : ℝ) * Exchange.size m 1 (f i) ^ 2 := by
    have h := integral_mono (Spatial.integrable_slice m (cg.norm.pow 2))
      ((integrable_finset_sum S hi).const_mul n) hg
    rw [integral_const_mul, integral_finset_sum S hi] at h
    simpa only [sq, integral_const_mul] using h
  apply le_of_sq_le_sq _ (mul_nonneg hn hB)
  rw [mul_pow, mul_pow]
  calc
    _ ≤ w ^ 2 * (n * ∑ i ∈ S, (c i : ℝ) * Exchange.size m 1 (f i) ^ 2) :=
      mul_le_mul_of_nonneg_left he (sq_nonneg _)
    _ = n * ∑ i ∈ S, (c i : ℝ) * (w * Exchange.size m 1 (f i)) ^ 2 := by
      rw [mul_left_comm, Finset.mul_sum (a := w ^ 2)]
      exact congrArg (n * ·) (Finset.sum_congr rfl fun _ _ => by ring)
    _ ≤ n * ∑ i ∈ S, (c i : ℝ) * B ^ 2 := by
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hw (Real.sqrt_nonneg _))
          (hb i hi) 2) (Nat.cast_nonneg _)) hn
    _ = _ := by rw [← Finset.sum_mul, ← mul_assoc, ← pow_two]

end Count

variable [DecidableEq κ]

theorem spatial_count (α : List κ) (t : κ) :
    ∑ i ∈ α.toFinset.erase t, (α.count i : ℝ) = ((α.length - α.count t : ℕ) : ℝ) := by
  have he : ∑ i ∈ α.toFinset, α.count i = α.length := by
    simpa only [List.toFinset_coe, Multiset.coe_count, Multiset.coe_card] using
      Multiset.toFinset_sum_count_eq (α : Multiset κ)
  rw [← Nat.cast_sum]
  apply congrArg Nat.cast
  by_cases ht : t ∈ α
  · have hc := Finset.sum_erase_add _ (fun i => α.count i) (List.mem_toFinset.mpr ht)
    rw [he] at hc
    exact Nat.eq_sub_of_add_eq hc
  · have ht' : t ∉ α.toFinset := by simpa using ht
    rw [Finset.erase_eq_of_not_mem ht', he, List.count_eq_zero_of_not_mem ht, Nat.sub_zero]

variable [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [Fintype ι]

/-- The differentiated spacing is the spacing of the full graph. -/
def Jhit (e : κ → D) (i : κ) (q : D → Frame.Q ι E) (x : D) : ℝ :=
  Chain.mixed e [i] (fun z => (q z).2.1.1) x

def V (e : κ → D) (β : List κ) (q r : D → Frame.Q ι E) (x : D) : E :=
  (Frame.H ι E (Chain.mixed e β (q - r) x)).1

def H (e : κ → D) (t : κ) (α : List κ) (q r : D → Frame.Q ι E) (x : D) : E :=
  -∑ i ∈ α.toFinset.erase t,
    α.count i • (Jhit e i q x • V e (Exchange.shift i t α) q r x)

@[simp] theorem empty (e : κ → D) (t : κ) (q r : D → Frame.Q ι E) (x : D) :
    H e t [] q r x = 0 := by simp [H]

omit [DecidableEq κ] in
theorem V_le (e : κ → D) (β : List κ) (q r : D → Frame.Q ι E) (x : D) :
    ‖V e β q r x‖ ≤ ‖Chain.mixed e β (q - r) x‖ := by
  let w := Chain.mixed e β (q-r) x
  exact (norm_fst_le w.2.2).trans ((norm_snd_le w.2).trans (norm_snd_le w))

variable [TopologicalSpace Ω] {e : κ → D} {t : κ} {α : List κ}
  {q r : T → D → Frame.Q ι E} {X : T → Ω → D}

omit [DecidableEq κ] in
theorem term_cont (hq : ∀ s, ContDiff ℝ ∞ (q s)) (hr : ∀ s, ContDiff ℝ ∞ (r s))
    (hX : ∀ s, Continuous (X s)) (e : κ → D) (i : κ) (β : List κ) (s : T) :
    Continuous (fun z => Jhit e i (q s) (X s z) • V e β (q s) (r s) (X s z)) :=
  ((Embedding.mixed_smooth e [i] (hq s).snd.fst.fst).continuous.comp (hX s)).smul
    ((Embedding.mixed_smooth e β ((hq s).sub (hr s))).continuous.comp (hX s)).snd.snd.fst

theorem H_cont (hq : ∀ s, ContDiff ℝ ∞ (q s)) (hr : ∀ s, ContDiff ℝ ∞ (r s))
    (hX : ∀ s, Continuous (X s)) (e : κ → D) (t : κ) (α : List κ) (s : T) :
    Continuous (fun z => H e t α (q s) (r s) (X s z)) :=
  (continuous_finset_sum _ fun i _ =>
    (term_cont hq hr hX e i (Exchange.shift i t α) s).const_smul (α.count i)).neg

variable [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {C : ℝ}

section Estimate

variable (hq : ∀ s, ContDiff ℝ ∞ (q s)) (hr : ∀ s, ContDiff ℝ ∞ (r s))
  (hX : ∀ s, Continuous (X s)) (hC : 0 ≤ C)
  (hJ : ∀ i, i ≠ t → ∀ s z, |Jhit e i (q s) (X s z)| ≤ C * Real.sqrt (P.J s z))
  (hF : ∀ β : List κ, β.length ≤ N → ∀ s,
    Slice.weight P d β.length (β.count t) s *
      Exchange.size m (P.J s) (fun z => Chain.mixed e β (q s - r s) (X s z)) ≤ P.F s)

include hq hr hX hC hJ hF

/-- One occurrence of a spatial letter. The energy is used at the
shifted word and the projection onto V has norm at most one. -/
theorem single {i : κ} (hi : i ∈ α) (hit : i ≠ t) (hα : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => Jhit e i (q s) (X s z) •
        V e (Exchange.shift i t α) (q s) (r s) (X s z)) ≤
      C * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  let β := Exchange.shift i t α
  have hβ : β.length ≤ N := (Exchange.shift_counts hi hit.symm).1.trans_le hα
  have hu := (Embedding.mixed_smooth e β ((hq s).sub (hr s))).continuous.comp (hX s)
  have hj := Filter.Eventually.of_forall (f := ae m) fun z => (P.pos s).le.trans (P.lo s z)
  have hp (z : Ω) : ‖Jhit e i (q s) (X s z) • V e β (q s) (r s) (X s z)‖ ≤
      C * Real.sqrt (P.J s z) * ‖Chain.mixed e β (q s - r s) (X s z)‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul (hJ i hit s z) (V_le _ _ _ _ _) (norm_nonneg _)
      (mul_nonneg hC (Real.sqrt_nonneg _))
  have hmeas := (term_cont hq hr hX e i β s).continuousOn.aestronglyMeasurable_of_isCompact
    (μ := m) isCompact_univ MeasurableSet.univ
  rw [Measure.restrict_univ] at hmeas
  exact (Singleton.transfer hj (Slice.positive P d α.length (α.count t) s).le
    (Real.rpow_pos_of_pos (P.pos s) (-3/10 : ℝ)).le hC
    (Singleton.space_time hi hit (P.pos s) (P.small s) (Weights.s₀ d))
    hmeas (Filter.Eventually.of_forall hp) ⟨int_sq m (P.cont s) hu, hF β hβ s⟩).2

/-- Counting the spatial letters gives the sharper constant |α| − p.
This estimate also holds at the top order. -/
theorem sharp (hα : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => H e t α (q s) (r s) (X s z)) ≤
      ((α.length - α.count t : ℕ) : ℝ) * C * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  have h := counted_sum (m := m) (α.toFinset.erase t) (fun i => α.count i)
    (fun i z => Jhit e i (q s) (X s z) • V e (Exchange.shift i t α) (q s) (r s) (X s z))
    (Slice.positive P d α.length (α.count t) s).le
    (mul_nonneg (mul_nonneg hC (Real.rpow_pos_of_pos (P.pos s) (-3/10 : ℝ)).le) (P.nonneg s))
    (fun i _ => term_cont hq hr hX e i _ s) (by
      intro i hi
      obtain ⟨hit, hmem⟩ := Finset.mem_erase.mp hi
      exact single hq hr hX hC hJ hF (List.mem_toFinset.mp hmem) hit hα s)
  rw [spatial_count, ← mul_assoc, ← mul_assoc] at h
  exact h

/-- Uniform version of the first estimate of (Q) for every lower order. -/
theorem bound (hα : α.length < N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => H e t α (q s) (r s) (X s z)) ≤
      (N : ℝ) * C * P.μ s ^ (-3/10 : ℝ) * P.F s := by
  refine (sharp hq hr hX hC hJ hF hα.le s).trans ?_
  have hc : ((α.length - α.count t : ℕ) : ℝ) ≤ N :=
    Nat.cast_le.mpr ((Nat.sub_le _ _).trans hα.le)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc hC) (Real.rpow_pos_of_pos (P.pos s) _).le) (P.nonneg s)

end Estimate
end
end Cusp.SpatialHits
