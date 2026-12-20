import Short

/-!
# Products with the original density in the central region

Each chain rule block has at most p time differentiations. The attached
perturbation can have p+1, but only if its order is below n. The loss
3/10 then fits into the saving 9/10 before taking the positive part.
This works also at orders for which the weight is one.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

theorem core_degree (s : ℝ) {k l n p : ℕ} (hk : k ≤ n) (hl : l ≤ p + 1)
    (he : l ≤ p ∨ k < n) : b s k l ≤ b s n p := by
  rcases he with ht | ho
  · exact b_mono s (Nat.cast_le.mpr hk) (Nat.cast_le.mpr ht)
  have ho' : (k : ℝ) + 1 ≤ n := by exact_mod_cast (ho : k + 1 ≤ n)
  have hl' : (l : ℝ) ≤ p + 1 := by exact_mod_cast hl
  apply max_le_max_left
  unfold degree
  linarith only [ho', hl']

variable {T Ω ι E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ}

/-- Keep the original density for the retained factor. If at least two
factors are high, selection uses the estimates for the whole product. -/
theorem Data.core_attached_product (h : Data m P d N e t X q r K C)
    {a b : List ι} {n p : ℕ} (hn : n ≤ N) (ha : a.length ≤ n) (ha' : a.count t ≤ p)
    (hb : b.length ≤ n) (hb' : b.count t ≤ p ∨ b.length < n)
    (ho : a.length + b.length ≤ n + 1) (ht : a.count t + b.count t ≤ p + 1)
    (c : OrderedFinpartition a.length) (S : Finset (Fin c.length)) :
    Control m P (Slice.weight P d n p)
      (fun s z => magnitude e X q r b s z * ∏ i ∈ S, magnitude e X q r (block a c i) s z) := by
  let β : Option (Fin c.length) → List ι := fun i => i.elim b (block a c)
  obtain ⟨horder, htime⟩ := subset_orders a t c S
  have h₁ : ∑ i ∈ S.insertNone, (β i).length ≤ n + 1 := by
    rw [Finset.sum_insertNone]
    change b.length + (∑ i ∈ S, (block a c i).length) ≤ n + 1
    omega
  have h₂ : ∑ i ∈ S.insertNone, (β i).count t ≤ p + 1 := by
    rw [Finset.sum_insertNone]
    change b.count t + (∑ i ∈ S, (block a c i).count t) ≤ p + 1
    omega
  have each (i : Option (Fin c.length)) :
      (β i).length ≤ n ∧ ((β i).count t ≤ p ∨ (β i).length < n) := by
    cases i with
    | none => exact ⟨hb, hb'⟩
    | some j =>
      obtain ⟨hk, hl⟩ := subset_orders a t c {j}
      rw [Finset.sum_singleton] at hk hl
      exact ⟨hk.trans ha, Or.inl (hl.trans ha')⟩
  have sel := Selection.select (h.factors β) S.insertNone Finset.insertNone_nonempty
    h.dim hn h₁ h₂ P rfl 0 (by norm_num) (by
      intro i hi s
      have hl := (Finset.single_le_sum (f := fun j => (β j).count t)
        (fun _ _ => Nat.zero_le _) hi).trans h₂
      have hw : Slice.weight P d n p s ≤ Slice.weight P d (β i).length ((β i).count t) s :=
        Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
          (core_degree _ (each i).1 hl (each i).2)
      rw [Real.rpow_zero, one_mul]
      exact (mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)).trans
        (h.bounds.energy (β i) ((each i).1.trans hn) s))
  refine (sel.of_eq fun s z =>
    (Finset.prod_insertNone (fun i => magnitude e X q r (β i) s z) S).symm).relax ?_
  intro s
  simp [Selection.adjusted]

set_option maxHeartbeats 650000 in
/-- A differentiated scalar coefficient times a projected perturbation.
No threshold on n or N is needed. -/
theorem Data.core_attached (h : Data m P d N e t X q r K C) {A : F → ℝ}
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) {a b : List ι} {n p : ℕ}
    (hn : n ≤ N) (ha : a.length ≤ n) (ha' : a.count t ≤ p)
    (hb : b.length ≤ n) (hb' : b.count t ≤ p ∨ b.length < n)
    (ho : a.length + b.length ≤ n + 1) (ht : a.count t + b.count t ≤ p + 1) :
    Control m P (Slice.weight P d n p)
      (fun s z => mixed e a (A ∘ q s) (X s z) *
        mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)) := by
  have hw (s : T) := (Slice.positive P d n p s).le
  let y (s : T) (z : Ω) := mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)
  let v (c : OrderedFinpartition a.length) (s : T) (z : Ω) :=
    iteratedFDeriv ℝ c.length A (q s (X s z))
      (fun i => mixed e (block a c i) (q s) (X s z)) * y s z
  have total := Control.sum (m := m) (P := P) Finset.univ v hw (by
    intro c _
    have each (i : Fin c.length) : (block a c i).length ≤ N := by
      rw [block_length]
      exact (c.partSize_le i).trans (ha.trans hn)
    obtain ⟨L,hL,hbound,_⟩ := Contraction.coefficient h.comp h.convex hA c.length
    exact attached_contraction (m := m) (P := P)
      (fun s z => iteratedFDeriv ℝ c.length A (q s (X s z)))
      (fun s z i => mixed e (block a c i) (q s) (X s z))
      (fun s z i => mixed e (block a c i) (r s) (X s z))
      y (magnitude e X q r b) hw (h.bounds.nonneg [])
      (fun s z i => h.background _ (each i) s z)
      hL (fun s z => hbound _ (h.here s z)) (norm_nonneg Z)
      (fun s z => by
        rw [magnitude, norm_norm]
        exact projection_difference e b (h.state s) (h.ref s) Z (X s z))
      (h.core_attached_product hn ha ha' hb hb' ho ht c))
  refine total.of_eq ?_
  intro s z
  rw [partition_sum e a (h.state s) hA, Finset.sum_mul]

end
end Cusp.Composition
