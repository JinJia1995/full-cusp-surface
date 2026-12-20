import Assemble
import Mathlib.Algebra.BigOperators.Option

/-!
# A differentiated coefficient multiplying one more perturbation

For each partition in the chain rule, a subset S selects the arguments
on which the perturbation is used. The additional perturbation occupies
the slot none. This makes the selected set nonempty even for S = ∅ and
also covers an undifferentiated coefficient.
-/

namespace Cusp.Composition

open MeasureTheory Slice Chain
open scoped ContDiff

noncomputable section

variable {T Ω ι E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A fixed coordinate projection commutes with every mixed derivative. -/
theorem mixed_projection (e : ι → E) (a : List ι) {q : E → F} (hq : ContDiff ℝ ∞ q)
    (Z : F →L[ℝ] ℝ) (x : E) :
    mixed e a (Z ∘ q) x = Z (mixed e a q x) := by
  rw [mixed_slots e a (Z.contDiff.comp hq), mixed_slots e a hq,
    Z.iteratedFDeriv_comp_left (contDiff_infty.mp hq a.length).contDiffAt (i := a.length) le_rfl]
  rfl

theorem projection_difference (e : ι → E) (b : List ι) {q r : E → F}
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) (Z : F →L[ℝ] ℝ) (x : E) :
    ‖mixed e b ((Z ∘ q) - (Z ∘ r)) x‖ ≤
      ‖Z‖ * ‖mixed e b q x - mixed e b r x‖ := by
  rw [mixed_sub e b (Z.contDiff.comp hq) (Z.contDiff.comp hr), Pi.sub_apply,
    mixed_projection e b hq, mixed_projection e b hr, ← map_sub]
  exact Z.le_opNorm _

variable [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω}

/-- Expand the coefficient in reference and perturbation arguments.
The extra scalar y is kept in every summand. -/
theorem attached_contraction {κ : Type*} [DecidableEq κ] [Fintype κ]
    (A : T → Ω → Contraction.Multi κ F ℝ) (u v : T → Ω → κ → F)
    (y M : T → Ω → ℝ) {w : T → ℝ} (hw : ∀ s, 0 ≤ w s)
    {C L D : ℝ} (hC : 0 ≤ C) (hv : ∀ s z i, ‖v s z i‖ ≤ C)
    (hL : 0 ≤ L) (hA : ∀ s z, ‖A s z‖ ≤ L)
    (hD : 0 ≤ D) (hy : ∀ s z, ‖y s z‖ ≤ D * ‖M s z‖)
    (products : ∀ S : Finset κ, Control m P w
      (fun s z => M s z * ∏ i ∈ S, ‖u s z i - v s z i‖)) :
    Control m P w (fun s z => A s z (u s z) * y s z) := by
  have hc := Control.sum (m := m) (P := P) (Finset.univ : Finset (Finset κ))
    (fun S s z => A s z (S.piecewise (u s z - v s z) (v s z)) * y s z) hw (by
      intro S _
      refine (products S).scale (C := (L * ∏ _i ∈ Sᶜ, C) * D)
        (mul_nonneg (mul_nonneg hL (Finset.prod_nonneg fun _ _ => hC)) hD) ?_
      intro s z
      have hp := Contraction.partial_bound S (A s z) (u s z - v s z) (v s z)
        (B := fun _ => C) (hA s z) (hv s z)
      simp only [Pi.sub_apply] at hp
      rw [norm_mul, norm_mul]
      exact (mul_le_mul hp (hy s z) (norm_nonneg _) ((norm_nonneg _).trans hp)).trans_eq
        (by ring))
  refine hc.of_eq ?_
  intro s z
  have he := (A s z).map_add_univ (u s z - v s z) (v s z)
  rw [sub_add_cancel] at he
  rw [he, Finset.sum_mul]

variable [DecidableEq ι] {d N : ℕ} {e : ι → E} {t : ι}
    {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ}

/-- The orders of the selected arguments plus b are charged to n+1,
and the time count is charged to p+1. Each order separately is at most n. -/
theorem Data.attached_product (h : Data m P d N e t X q r K C)
    {a b : List ι} {n p : ℕ} (hn : n ≤ N) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ho : a.length + b.length ≤ n + 1) (ht : a.count t + b.count t ≤ p + 1)
    (c : OrderedFinpartition a.length) (S : Finset (Fin c.length)) :
    Control m (Selection.flat P) (Selection.adjusted P d n p (-4/5))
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
  have h₃ (i : Option (Fin c.length)) (_hi : i ∈ S.insertNone) : (β i).length ≤ n := by
    cases i with
    | none => exact hb
    | some j =>
      change (block a c j).length ≤ n
      rw [block_length]
      exact (c.partSize_le j).trans ha
  have sel := Selection.rough (h.factors β) S.insertNone Finset.insertNone_nonempty
    h.dim hn h₁ h₂ h₃
  exact sel.of_eq fun s z =>
    (Finset.prod_insertNone (fun i => magnitude e X q r (β i) s z) S).symm

set_option maxHeartbeats 650000 in
/-- Section 8. A coefficient differentiated a times multiplies a projected
perturbation differentiated b times. The unweighted cost is μ^(-4/5). -/
theorem Data.attached (h : Data m P d N e t X q r K C) {A : F → ℝ}
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) {a b : List ι} {n p : ℕ}
    (hn : n ≤ N) (ha : a.length ≤ n) (hb : b.length ≤ n)
    (ho : a.length + b.length ≤ n + 1) (ht : a.count t + b.count t ≤ p + 1) :
    Control m (Selection.flat P) (Selection.adjusted P d n p (-4/5))
      (fun s z => mixed e a (A ∘ q s) (X s z) *
        mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)) := by
  have hw (s : T) := (Selection.adjusted_pos P d n p (-4/5) s).le
  let y (s : T) (z : Ω) := mixed e b ((Z ∘ q s) - (Z ∘ r s)) (X s z)
  let v (c : OrderedFinpartition a.length) (s : T) (z : Ω) :=
    iteratedFDeriv ℝ c.length A (q s (X s z))
      (fun i => mixed e (block a c i) (q s) (X s z)) * y s z
  have total := Control.sum (m := m) (P := Selection.flat P) Finset.univ v hw (by
    intro c _
    have each (i : Fin c.length) : (block a c i).length ≤ N := by
      rw [block_length]
      exact (c.partSize_le i).trans (ha.trans hn)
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
      (h.attached_product hn ha hb ho ht c))
  refine total.of_eq ?_
  intro s z
  rw [partition_sum e a (h.state s) hA, Finset.sum_mul]

end
end Cusp.Composition
