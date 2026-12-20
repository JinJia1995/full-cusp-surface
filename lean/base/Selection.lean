import Product
import Indexing

/-!
# Choosing which factors to estimate in the square integral

The high set is computed from the orders of the factors. Its cardinality
determines which of the two estimates is available. A factor whose order
exceeds N - sob is never estimated by spatial embedding.
-/
namespace Cusp.Selection
open MeasureTheory Weights Exchange Slice
noncomputable section

variable {T Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {N n p d : ℕ}
  {o q : ι → ℕ} {v : ι → T → Ω → ℝ} {C : ι → ℝ}

/-- C i contains the fixed constants for the i-th field. The last input
is the pointwise estimate at each admissible order. -/
structure Factors (m : Measure Ω) (P : Family T Ω) (d N : ℕ)
    (o q : ι → ℕ) (v : ι → T → Ω → ℝ) (C : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ C i
  cont : ∀ i s, Continuous (v i s)
  energy : ∀ i, o i ≤ N → ∀ s,
    Slice.weight P d (o i) (q i) s * size m (P.J s) (v i s) ≤ C i * P.F s
  low : ∀ i, o i < 7 * sob d → ∀ s z, |v i s z| ≤ C i
  high : ∀ i, 7 * sob d ≤ o i → o i + sob d ≤ N → ∀ s z,
    |v i s z| ≤ C i * P.F s * P.μ s ^
      (-(b (s₀ d) ((o i : ℝ) + sob d) (q i) + 1/2))

def high (S : Finset ι) (o : ι → ℕ) (d : ℕ) := S.filter fun i => 7 * sob d ≤ o i

theorem room (S : Finset ι) (hd : 2 ≤ d) (ho : ∑ i ∈ S, o i ≤ N+1)
    (hh : 2 ≤ (high S o d).card) (i : ι) (hi : i ∈ high S o d) :
    o i + sob d ≤ N := by
  classical
  obtain ⟨j,hj,hne⟩ := Finset.exists_ne_of_one_lt_card hh i
  have hj' := Finset.mem_filter.mp hj
  have hi' := (Finset.mem_filter.mp hi).1
  have hu : o j ≤ ∑ k ∈ S.erase i, o k :=
    Finset.single_le_sum (f := o) (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hne,hj'.1⟩)
  have hv := Finset.add_sum_erase S o hi'
  have hh' : 2 ≤ sob d := by unfold sob; omega
  omega

theorem retain (S : Finset ι) (hn : S.Nonempty) (h : (high S o d).card < 2) :
    ∃ i ∈ S, ∀ j ∈ S, j ≠ i → o j < 7 * sob d := by
  by_cases ex : (high S o d).Nonempty
  · obtain ⟨i,hi⟩ := ex
    refine ⟨i,(Finset.mem_filter.mp hi).1,?_⟩
    intro j hj hne
    by_contra! h'
    have h1 : (high S o d).card ≤ 1 := by omega
    exact hne (Finset.card_le_one.mp h1 _ (Finset.mem_filter.mpr ⟨hj,h'⟩) _ hi)
  · obtain ⟨i,hi⟩ := hn
    refine ⟨i,hi,?_⟩
    intro j hj _
    by_contra! h'
    exact ex ⟨j,Finset.mem_filter.mpr ⟨hj,h'⟩⟩

def flat (P : Family T Ω) : Family T Ω where
  μ := P.μ
  F := P.F
  J := fun _ _ => 1
  cont := fun _ => continuous_const
  small := P.small
  pos := P.pos
  lo := fun s _ => P.small s
  hi := fun _ _ => le_rfl
  boot := P.boot
  nonneg := P.nonneg

def adjusted (P : Family T Ω) (d n p : ℕ) (r : ℝ) (s : T) :=
  Slice.weight P d n p s / (P.μ s ^ r)

omit [MeasurableSpace Ω] in
theorem adjusted_pos (P : Family T Ω) (d n p : ℕ) (r : ℝ) (s : T) :
    0 < adjusted P d n p r s :=
  div_pos (Slice.positive _ _ _ _ _) (Real.rpow_pos_of_pos (P.pos s) _)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

omit [CompactSpace Ω] [IsFiniteMeasure m] in
theorem low_bound (h : Factors m P d N o q v C) (S : Finset ι)
    (hl : ∀ i ∈ S, o i < 7 * sob d) (s : T) :
    Product.Bounded m S (fun i => v i s) C :=
  ⟨fun i _ => h.nonneg i,fun i _ => (h.cont i s).aemeasurable,
    fun i hi => Filter.Eventually.of_forall (h.low i (hl i hi) s)⟩

omit [CompactSpace Ω] in
theorem many (h : Factors m P d N o q v C) (S : Finset ι) (hd : 2 ≤ d)
    (hn : n ≤ N) (ho : ∑ i ∈ S, o i ≤ n+1) (hq : ∑ i ∈ S, q i ≤ p+1)
    (hh : 2 ≤ (high S o d).card) (R : Family T Ω) (hR : R.F = P.F)
    (r : ℝ) (hr : r ≤ 2) :
    Control m R (adjusted P d n p r) (fun s z => ∏ i ∈ S, v i s z) := by
  classical
  let H := high S o d
  let U := S \ H
  have sub : H ⊆ S := Finset.filter_subset _ _
  have lo (i : ι) (hi : i ∈ U) : o i < 7*sob d := by
    obtain ⟨hi',hx⟩ := Finset.mem_sdiff.mp hi
    exact lt_of_not_ge fun he => hx (Finset.mem_filter.mpr ⟨hi',he⟩)
  have hs : ∑ i ∈ H, (o i : ℝ) ≤ (n:ℝ)+1 := by
    have hv : ∑ i ∈ H, o i ≤ n+1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans ho
    exact_mod_cast hv
  have ht : ∑ i ∈ H, (q i : ℝ) ≤ (p:ℝ)+1 := by
    have hv : ∑ i ∈ H, q i ≤ p+1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans hq
    exact_mod_cast hv
  let D := Real.sqrt (m.real Set.univ) * (∏ i ∈ U, C i) * (∏ i ∈ H, C i)
  have hd' : 0 ≤ D := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
    (Finset.prod_nonneg fun i _ => h.nonneg i)) (Finset.prod_nonneg fun i _ => h.nonneg i)
  refine of_size (fun s => continuous_finset_prod _ fun i _ => h.cont i s) hd' ?_
  intro s
  have hJ (z) : 0 ≤ R.J s z ∧ R.J s z ≤ 1 :=
    ⟨(R.pos s).le.trans (R.lo s z), R.hi s z⟩
  have highB : Product.Bounded m H (fun i => v i s)
      (fun i => C i * P.F s * P.μ s ^ (-(b (s₀ d) ((o i : ℝ)+sob d) (q i) + 1/2))) := by
    refine ⟨fun i _ => mul_nonneg (mul_nonneg (h.nonneg i) (P.nonneg s))
      (Real.rpow_nonneg (P.pos s).le _),fun i _ => (h.cont i s).aemeasurable,?_⟩
    intro i hi
    exact Filter.Eventually.of_forall (h.high i (Finset.mem_filter.mp hi).2
      (room S hd (ho.trans (Nat.add_le_add_right hn 1)) hh i hi) s)
  have hl := low_bound h U lo s
  have hem := Product.several_composition hd hh (fun i => o i) (fun i => q i)
    (fun _ => sob d) C hs ht (fun i hi => by
      change 7 * (sob d : ℝ) ≤ (o i : ℝ)
      exact_mod_cast (show 7 * sob d ≤ o i from (Finset.mem_filter.mp hi).2))
    (fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl) (fun i _ => h.nonneg i)
    (P.pos s) (P.small s) (P.nonneg s) (P.boot s)
    (R.cont s).aemeasurable (Filter.Eventually.of_forall hJ)
    (continuous_finset_prod U (fun i _ => h.cont i s)).aemeasurable
    (Finset.prod_nonneg hl.nonneg) hl.product highB
  have eq (z : Ω) : (∏ i ∈ U, v i s z) * ∏ i ∈ H, v i s z = ∏ i ∈ S, v i s z :=
    Finset.prod_sdiff sub
  have eq' : (fun z => (∏ i ∈ U, v i s z) * ∏ i ∈ high S o d, v i s z) =
      (fun z => ∏ i ∈ S, v i s z) := funext eq
  rw [eq'] at hem
  rw [hR,adjusted,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)]
  have hh' : P.μ s ^ 2 ≤ P.μ s ^ r := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s) (by norm_num; exact hr)
  have hsq : P.F s ^ 2 ≤ P.F s := by nlinarith [P.boot s,P.nonneg s]
  refine hem.trans ?_
  change D * _ * _ ≤ D * _ * _
  rw [mul_right_comm D (P.μ s ^ 2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hsq hd') hh' (sq_nonneg _)
    (mul_nonneg hd' (P.nonneg s))

theorem select (h : Factors m P d N o q v C) (S : Finset ι) (hne : S.Nonempty)
    (hd : 2 ≤ d) (hn : n ≤ N) (ho : ∑ i ∈ S, o i ≤ n+1) (hq : ∑ i ∈ S, q i ≤ p+1)
    (R : Family T Ω) (hR : R.F = P.F) (r : ℝ) (hr : r ≤ 2)
    (one : ∀ i ∈ S, ∀ s, Slice.weight P d n p s * size m (R.J s) (v i s) ≤
      P.μ s ^ r * (C i * P.F s)) :
    Control m R (adjusted P d n p r) (fun s z => ∏ i ∈ S, v i s z) := by
  classical
  by_cases hh : 2 ≤ (high S o d).card
  · exact many h S hd hn ho hq hh R hR r hr
  obtain ⟨i,hi,hlo⟩ := retain S hne (lt_of_not_ge hh)
  have hc := Finset.prod_nonneg (s := S.erase i) (f := C) (fun j _ => h.nonneg j)
  refine of_size (fun s => continuous_finset_prod _ fun j _ => h.cont j s)
    (mul_nonneg (h.nonneg i) hc) ?_
  intro s
  have hb := low_bound h (S.erase i) (fun j hj =>
    hlo j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1) s
  have hJ : ∀ᵐ z ∂m, 0 ≤ R.J s z :=
    Filter.Eventually.of_forall fun z => (R.pos s).le.trans (R.lo s z)
  have hm := (Product.bounded_product hb hJ (int_sq m (R.cont s) (h.cont i s))).2
  have he (z : Ω) : v i s z * ∏ j ∈ S.erase i, v j s z = ∏ j ∈ S, v j s z :=
    Finset.mul_prod_erase S (fun j => v j s z) hi
  simp only [he] at hm
  rw [adjusted,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _),hR]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (Slice.positive P d n p s).le
    _ = Slice.weight P d n p s * size m (R.J s) (v i s) * ∏ j ∈ S.erase i, C j := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (one i hi s) hc
    _ = _ := by ring

theorem composition (h : Factors m P d N o q v C) (S : Finset ι) (hne : S.Nonempty)
    (hd : 2 ≤ d) (hn : n ≤ N) (ho : ∑ i ∈ S, o i ≤ n) (hq : ∑ i ∈ S, q i ≤ p) :
    Control m P (Slice.weight P d n p) (fun s z => ∏ i ∈ S, v i s z) := by
  have he := select h S hne hd hn (ho.trans (Nat.le_succ n)) (hq.trans (Nat.le_succ p))
    P rfl 0 (by norm_num) (by
      intro i hi s
      have ho' := (Finset.single_le_sum (f := o) (fun _ _ => Nat.zero_le _) hi).trans ho
      have hq' := (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans hq
      rw [Real.rpow_zero,one_mul]
      have hw : Slice.weight P d n p s ≤ Slice.weight P d (o i) (q i) s :=
        Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
          (b_mono _ (Nat.cast_le.mpr ho') (Nat.cast_le.mpr hq'))
      exact (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans
        (h.energy i (ho'.trans hn) s))
  exact he.relax fun s => by simp [adjusted]


/-- Remove the density only after selecting the derivative to be retained.
The multiple-high case is covered by the very same choice of target r. -/
theorem unweighted (h : Factors m P d N o q v C) (S : Finset ι) (hne : S.Nonempty)
    (hd : 2 ≤ d) (hn : n ≤ N) (ho : ∑ i ∈ S, o i ≤ n+1) (hq : ∑ i ∈ S, q i ≤ p+1)
    (ha : ∀ i ∈ S, o i ≤ n) {r : ℝ} (hr : r ≤ 2)
    (cost : ∀ i ∈ S, r ≤ b (s₀ d) n p - b (s₀ d) (o i) (q i) - 1/2) :
    Control m (flat P) (adjusted P d n p r) (fun s z => ∏ i ∈ S, v i s z) := by
  refine select h S hne hd hn ho hq (flat P) rfl r hr ?_
  intro i hi s
  have hb := (Product.remove_density (P.pos s) (Filter.Eventually.of_forall (P.lo s))
    (h.cont i s).aemeasurable (int_sq m (P.cont s) (h.cont i s))).2
  refine (mul_le_mul_of_nonneg_left hb (Slice.positive P d n p s).le).trans ?_
  exact Product.transfer (P.pos s) (P.small s) (Real.sqrt_nonneg _)
    (h.energy i ((ha i hi).trans hn) s) (cost i hi)

theorem rough (h : Factors m P d N o q v C) (S : Finset ι) (hne : S.Nonempty)
    (hd : 2 ≤ d) (hn : n ≤ N) (ho : ∑ i ∈ S, o i ≤ n+1) (hq : ∑ i ∈ S, q i ≤ p+1)
    (ha : ∀ i ∈ S, o i ≤ n) :
    Control m (flat P) (adjusted P d n p (-4/5)) (fun s z => ∏ i ∈ S, v i s z) := by
  refine unweighted h S hne hd hn ho hq ha (by norm_num) ?_
  intro i hi
  have ht : (q i : ℝ) ≤ p+1 := by
    exact_mod_cast (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans hq
  linarith only [commutator_cost (s₀ d) (Nat.cast_le.mpr (ha i hi)) ht]

theorem lower_order (h : Factors m P d N o q v C) (S : Finset ι) (hne : S.Nonempty)
    (hd : 2 ≤ d) (hn : 2*s₀ d ≤ N)
    (ho : ∑ i ∈ S, o i ≤ N+1) (hq : ∑ i ∈ S, q i ≤ p+1)
    (ha : ∀ i ∈ S, o i < N) :
    Control m (flat P) (adjusted P d N p (1/10)) (fun s z => ∏ i ∈ S, v i s z) := by
  refine unweighted h S hne hd le_rfl ho hq (fun i hi => (ha i hi).le) (by norm_num) ?_
  intro i hi
  have ht : (q i : ℝ) ≤ p+1 := by
    exact_mod_cast (Finset.single_le_sum (f := q) (fun _ _ => Nat.zero_le _) hi).trans hq
  have hi' : (o i : ℝ) + 1 ≤ N := by exact_mod_cast (ha i hi : o i + 1 ≤ N)
  exact single_factor_gain (top_threshold hd hn) (Nat.cast_nonneg _)
    (le_sub_iff_add_le.mpr hi') ht

end
end Cusp.Selection
