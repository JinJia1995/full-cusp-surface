import Application
import Attachment

/-!
# Products below the highest order in Section 8

A missing derivative saves nine tenths of a power of μ. One extra
time index uses three tenths, and removing the density uses one half.
The remaining tenth applies both to an isolated coefficient difference
and to a differentiated coefficient multiplying a perturbation.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι E F G : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ}

/-- Apply the weight comparison to the continuous majorant supplied
by the composition estimate, including the case of an empty word. -/
theorem Data.short_coefficient (h : Data m P d N e t X q r K C)
    {f : F → G} (hf : ContDiff ℝ ∞ f) {a : List ι} {p : ℕ}
    (htop : 2*s₀ d ≤ (N : ℝ)) (ha : a.length < N) (ht : a.count t ≤ p + 1) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s z => mixed e a ((f ∘ q s) - (f ∘ r s)) (X s z)) := by
  obtain ⟨L,hL,hd⟩ := h.control hf ha.le
  refine ⟨L,hL,?_⟩
  intro s
  obtain ⟨u,hu,hu',hw⟩ := hd s
  refine ⟨u,hu,hu',?_⟩
  have hsize := (Product.remove_density (P.pos s) (Filter.Eventually.of_forall (P.lo s))
    hu.aemeasurable (int_sq m (P.cont s) hu)).2
  change Selection.adjusted P d N p (1/10) s * Exchange.size m 1 u ≤ L * P.F s
  rw [Selection.adjusted,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _),
    mul_comm (L * P.F s)]
  refine (mul_le_mul_of_nonneg_left hsize (Slice.positive P d N p s).le).trans ?_
  refine Product.transfer (P.pos s) (P.small s) (Real.sqrt_nonneg _) hw ?_
  have hi' : (a.length : ℝ) + 1 ≤ N := by exact_mod_cast (ha : a.length + 1 ≤ N)
  have ht' : (a.count t : ℝ) ≤ p + 1 := by exact_mod_cast ht
  exact single_factor_gain (top_threshold h.dim htop) (Nat.cast_nonneg _)
    (le_sub_iff_add_le.mpr hi') ht'

/-- The extra factor indexed by none and every selected chain rule block
have order strictly below N, even when their orders sum to N+1. -/
theorem Data.short_attached_product (h : Data m P d N e t X q r K C)
    {a b : List ι} {p : ℕ} (htop : 2*s₀ d ≤ (N : ℝ)) (ha : a.length < N) (hb : b.length < N)
    (ho : a.length + b.length ≤ N + 1) (ht : a.count t + b.count t ≤ p + 1)
    (c : OrderedFinpartition a.length) (S : Finset (Fin c.length)) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s z => magnitude e X q r b s z * ∏ i ∈ S, magnitude e X q r (block a c i) s z) := by
  let β : Option (Fin c.length) → List ι := fun i => i.elim b (block a c)
  obtain ⟨horder, htime⟩ := subset_orders a t c S
  have h₁ : ∑ i ∈ S.insertNone, (β i).length ≤ N + 1 := by
    rw [Finset.sum_insertNone]
    change b.length + (∑ i ∈ S, (block a c i).length) ≤ N + 1
    omega
  have h₂ : ∑ i ∈ S.insertNone, (β i).count t ≤ p + 1 := by
    rw [Finset.sum_insertNone]
    change b.count t + (∑ i ∈ S, (block a c i).count t) ≤ p + 1
    omega
  have h₃ (i : Option (Fin c.length)) (_hi : i ∈ S.insertNone) : (β i).length < N := by
    cases i with
    | none => exact hb
    | some j =>
      change (block a c j).length < N
      rw [block_length]
      exact lt_of_le_of_lt (c.partSize_le j) ha
  have sel := Selection.lower_order (h.factors β) S.insertNone Finset.insertNone_nonempty
    h.dim htop h₁ h₂ h₃
  exact sel.of_eq fun s z =>
    (Finset.prod_insertNone (fun i => magnitude e X q r (β i) s z) S).symm

set_option maxHeartbeats 650000 in
/-- Section 8. A coefficient differentiated a times multiplies a projected
perturbation differentiated b times. Both orders are below N. -/
theorem Data.short_attached (h : Data m P d N e t X q r K C) {A : F → ℝ}
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) {a b : List ι} {p : ℕ}
    (htop : 2*s₀ d ≤ (N : ℝ)) (ha : a.length < N) (hb : b.length < N)
    (ho : a.length + b.length ≤ N + 1) (ht : a.count t + b.count t ≤ p + 1) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (1/10))
      (fun s z => mixed e a (A ∘ q s) (X s z) *
        mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)) := by
  have hw (s : T) := (Selection.adjusted_pos P d N p (1/10) s).le
  let y (s : T) (z : Ω) := mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)
  let v (c : OrderedFinpartition a.length) (s : T) (z : Ω) :=
    iteratedFDeriv ℝ c.length A (q s (X s z))
      (fun i => mixed e (block a c i) (q s) (X s z)) * y s z
  have total := Control.sum (m := m) (P := Selection.flat P) Finset.univ v hw (by
    intro c _
    have each (i : Fin c.length) : (block a c i).length ≤ N := by
      rw [block_length]
      exact (c.partSize_le i).trans ha.le
    obtain ⟨L,hL,hbound,_⟩ := Contraction.coefficient h.comp h.convex hA c.length
    exact attached_contraction (m := m) (P := Selection.flat P)
      (fun s z => iteratedFDeriv ℝ c.length A (q s (X s z)))
      (fun s z i => mixed e (block a c i) (q s) (X s z))
      (fun s z i => mixed e (block a c i) (r s) (X s z))
      y (magnitude e X q r b) hw (h.bounds.nonneg [])
      (fun s z i => h.background _ (each i) s z)
      hL (fun s z => hbound _ (h.here s z)) (norm_nonneg Z)
      (fun s z => by
        rw [magnitude, norm_norm]
        exact projection_difference e b (h.state s) (h.ref s) Z (X s z))
      (h.short_attached_product htop ha hb ho ht c))
  refine total.of_eq ?_
  intro s z
  rw [partition_sum e a (h.state s) hA, Finset.sum_mul]

end
end Cusp.Composition
