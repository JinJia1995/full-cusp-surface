import GraphMass
import RawSquare

/-!
# The cost of one transverse derivative below top order

The full strip density bounds the spacing times the squared norm of the
graph difference. Prepending a transverse derivative preserves the time
count. Thus comparison of the two squared weights costs at most μ^(-9/5),
even when the new word has length N.
-/

namespace Cusp.StripNorm.Window
open MeasureTheory Weights Chain Frame Set

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype κ] [DecidableEq κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ}
  {d N : ℕ} {e : κ → D} {t a : κ} {y : ι → κ} {X : ℝ → Ω → D}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {χ : Ω → ℝ} {l : D →L[ℝ] ℝ}
  {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {B : Finset (List κ)}
  {C t₀ t₁ τ M H : ℝ} {K : Set (Q ι E)}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem field_mass (ht : τ ∈ Icc t₀ t₁) (α : List κ) (ha : α.length ≤ N) :
    Integrable (fun z => J τ z * ‖mixed e α (q-r) (X τ z)‖ ^ 2) m ∧
    Exchange.weight (μ τ) (s₀ d) t α ^ 2 *
      (∫ z, J τ z * ‖mixed e α (q-r) (X τ z)‖ ^ 2 ∂m) ≤
      (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hi := Spatial.integrable_slice m
    (hj.mul (((Composition.smooth e α w.slab.field).continuous.comp hx).norm.pow 2))
  obtain ⟨hd, hb⟩ := w.word_mass ht α ha
  have hp := integral_mono hi hd fun z =>
    full_sq _ _ (w.slab.jpos τ ht z).le (w.slab.upper τ ht z)
  exact ⟨hi, (mul_le_mul_of_nonneg_left hp (sq_nonneg _)).trans hb⟩

variable [Nonempty Ω]

theorem shift_mass (ht : τ ∈ Icc t₀ t₁) (hy : ∀ i, y i ≠ t)
    (α : List κ) (ha : α.length < N) :
    Integrable (fun z => J τ z * Equivalence.sq
      (fun i => mixed e (y i :: α) (q-r) (X τ z))) m ∧
    Exchange.weight (μ τ) (s₀ d) t α ^ 2 *
      (∫ z, J τ z * Equivalence.sq (fun i => mixed e (y i :: α) (q-r) (X τ z)) ∂m) ≤
      (Fintype.card ι : ℝ) * μ τ ^ (-(9 : ℝ)/5) *
        (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 := by
  have hm := w.slab.pos τ ht
  have h1 : μ τ ≤ 1 := by
    let z := Classical.arbitrary Ω
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  let f := fun i z => J τ z * ‖mixed e (y i :: α) (q-r) (X τ z)‖ ^ 2
  have hi (i : ι) : Integrable (f i) m := (w.field_mass ht (y i :: α) ha).1
  have hb (i : ι) : Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, f i z ∂m) ≤
      μ τ ^ (-(9 : ℝ)/5) * (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 := by
    have hv : 0 ≤ ∫ z, f i z ∂m :=
      integral_nonneg fun z => mul_nonneg (w.slab.jpos τ ht z).le (sq_nonneg _)
    have hw := pow_le_pow_left₀ (Exchange.weight_pos hm (s₀ d) t α).le
      (Exchange.weight_step (hy i) hm h1 (s₀ d) α) 2
    have hr : (μ τ ^ (-(9 : ℝ)/10)) ^ 2 = μ τ ^ (-(9 : ℝ)/5) := by
      rw [pow_two, ← Real.rpow_add hm]
      norm_num
    rw [mul_pow, hr] at hw
    refine (mul_le_mul_of_nonneg_right hw hv).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.field_mass ht (y i :: α) ha).2
      (Real.rpow_nonneg hm.le _)
  simp only [Equivalence.sq, Finset.mul_sum]
  refine ⟨integrable_finset_sum Finset.univ (fun i _ => hi i), ?_⟩
  rw [integral_finset_sum Finset.univ (fun i _ => hi i), Finset.mul_sum]
  refine (Finset.sum_le_sum (fun i _ => hb i)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

end Cusp.StripNorm.Window
