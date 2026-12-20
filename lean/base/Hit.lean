import Rough
import Singleton

/-!
# A single derivative on a principal coefficient at top order

Write β = τ :: α.erase i for the remaining derivative list. When i is
spatial the coefficient supplies √J, or the component at β has a separate
unweighted estimate. When i is time, τ must be spatial. Then the gain in
the weight at β pays part of the cost of removing √J. The excluded case
i = τ = t retains its original time count in the principal energy.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff
noncomputable section

variable {T Ω ι : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    {P : Family T Ω} {m : Measure Ω} {d N : ℕ} {B : ℝ}

section Ratio
variable [DecidableEq ι] {i t τ : ι} {α : List ι}

/-- A time hit requires removing the density from the state factor. -/
def discount (μ : ℝ) (i t : ι) : ℝ := if i = t then Real.sqrt μ else 1

theorem discount_range (i t : ι) {μ : ℝ} (hμ : 0 < μ) (h1 : μ ≤ 1) :
    0 < discount μ i t ∧ discount μ i t ≤ 1 := by
  unfold discount
  split
  · exact ⟨Real.sqrt_pos.mpr hμ, Real.sqrt_le_one.mpr h1⟩
  · exact ⟨zero_lt_one, le_rfl⟩

theorem discount_coefficient {μ j : ℝ} (hμ : 0 < μ) (hj : μ ≤ j) (hB : 0 ≤ B) (i t : ι) :
    B * (if i = t then 1 else Real.sqrt j) ≤ B / discount μ i t * Real.sqrt j := by
  by_cases h : i = t
  · rw [if_pos h, mul_one, discount, if_pos h]
    have hp := Real.sqrt_pos.mpr hμ
    exact (div_mul_cancel₀ B hp.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hj) (div_nonneg hB hp.le))
  · simp [discount, h]

omit [MeasurableSpace Ω] in
theorem hit_ratio (P : Family T Ω) (hd : 2 ≤ d) (hα : α.length = N)
    (hN : 2 * s₀ d ≤ (N : ℝ)) (hi : i ∈ α) (hτ : i = t → τ ≠ t) (s : T) :
    Selection.adjusted P d N (α.count t) (-3/10) s ≤
      discount (P.μ s) i t * Slice.weight P d (Exchange.shift i τ α).length
        ((Exchange.shift i τ α).count t) s := by
  subst N
  rw [Selection.adjusted, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)]
  change Exchange.weight (P.μ s) (s₀ d) t α ≤
    discount (P.μ s) i t *
      Exchange.weight (P.μ s) (s₀ d) t (Exchange.shift i τ α) * _
  rw [mul_right_comm]
  have hp := (Exchange.weight_pos (P.pos s) (s₀ d) t (Exchange.shift i τ α)).le
  by_cases hit : i = t
  · subst i
    rw [Exchange.weight_shift hi (hτ rfl) (P.pos s) (top_threshold hd hN), discount,
      if_pos rfl, Real.sqrt_eq_rpow, ← Real.rpow_add (P.pos s)]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s) (by norm_num)) hp
  rw [discount, if_neg hit, one_mul]
  by_cases h : τ = t
  · subst τ
    exact Singleton.space_time hi hit (P.pos s) (P.small s) _
  rw [Singleton.space_space hi hit h]
  apply le_mul_of_one_le_left hp
  simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
    (P.pos s) (P.small s) (show (-3/10 : ℝ) ≤ 0 by norm_num)

end Ratio

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/-- The factor R in the weight comparison cancels its inverse in the
coefficient bound. Constants in the conclusion are uniform in the slice. -/
theorem hit_transfer {u a : T → Ω → ℝ} {v w R : T → ℝ}
    (hu : Control m P w u) (cu : ∀ s, Continuous (u s)) (ca : ∀ s, Continuous (a s))
    (hB : 0 ≤ B) (hv : ∀ s, 0 ≤ v s) (hw : ∀ s, 0 ≤ w s) (hR : ∀ s, 0 < R s)
    (hratio : ∀ s, v s ≤ R s * w s)
    (ha : ∀ s z, ‖a s z‖ ≤ B / R s * Real.sqrt (P.J s z)) :
    Control m (Selection.flat P) v (fun s z => a s z * u s z) := by
  obtain ⟨D, hD, H⟩ := hu.estimate hw cu
  refine of_size (fun s => (ca s).mul (cu s)) (mul_nonneg hB hD) ?_
  intro s
  have hs : Singleton.Controlled m (P.J s) (w s) (D * P.F s) (u s) :=
    ⟨int_sq m (P.cont s) (cu s), H s⟩
  have hp : ∀ᵐ z ∂m, ‖a s z * u s z‖ ≤ B / R s * Real.sqrt (P.J s z) * ‖u s z‖ := by
    refine Filter.Eventually.of_forall fun z => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (ha s z) (norm_nonneg _)
  have bound := (Singleton.transfer (f := fun z => a s z * u s z)
    (Filter.Eventually.of_forall fun z => (P.pos s).le.trans (P.lo s z))
    (hv s) (hR s).le (div_nonneg hB (hR s).le) (hratio s)
    ((ca s).mul (cu s)).aestronglyMeasurable hp hs).2
  rw [div_mul_cancel₀ B (hR s).ne', ← mul_assoc] at bound
  exact bound

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [DecidableEq ι]
    {e : ι → E} {t i τ : ι} {X : T → Ω → E} {q r : T → E → F}
    {K : Set F} {C : ℝ} {α : List ι} {A : F → ℝ}

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
/-- Project the given state estimate onto a fixed scalar component. -/
theorem Data.projected_control (h : Data m P d N e t X q r K C)
    (Z : F →L[ℝ] ℝ) {β : List ι} (hβ : β.length ≤ N) :
    Control m P (Slice.weight P d β.length (β.count t))
      (fun s z => mixed e β ((Z ∘ q s) - (Z ∘ r s)) (X s z)) := by
  have base : Control m P (Slice.weight P d β.length (β.count t)) (magnitude e X q r β) :=
    of_size (h.bounds.cont β) (h.bounds.nonneg β) (h.bounds.energy β hβ)
  refine base.scale (norm_nonneg Z) ?_
  intro s z
  rw [magnitude, norm_norm]
  exact projection_difference e β (h.state s) (h.ref s) Z _

/-- For the first alternative, a spatial hit supplies √J and a time hit
uses the weight gain. For the second alternative the input component is
already controlled in the unweighted spatial integral. -/
theorem Data.hit (h : Data m P d N e t X q r K C)
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) (hα : α.length = N)
    (hN : 2 * s₀ d ≤ (N : ℝ)) (hi : i ∈ α) (hτ : i = t → τ ≠ t) (hB : 0 ≤ B)
    (hcase :
      (∀ s z, ‖Commutator.directional e i (A ∘ q s) (X s z)‖ ≤
        B * (if i = t then 1 else Real.sqrt (P.J s z))) ∨
      ((∀ s z, ‖Commutator.directional e i (A ∘ q s) (X s z)‖ ≤ B) ∧
        Control m (Selection.flat P)
          (Slice.weight P d (Exchange.shift i τ α).length ((Exchange.shift i τ α).count t))
          (fun s z => mixed e (Exchange.shift i τ α) ((Z ∘ q s) - (Z ∘ r s)) (X s z)))) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
      (fun s z => Commutator.directional e i (A ∘ q s) (X s z) *
        mixed e (Exchange.shift i τ α) ((Z ∘ q s) - (Z ∘ r s)) (X s z)) := by
  have hratio := hit_ratio P h.dim hα hN hi hτ
  rcases hcase with hd | ⟨hd, hflat⟩
  · have hlen : (Exchange.shift i τ α).length ≤ N := by
      have hp := List.length_pos_of_mem hi
      rw [Exchange.shift, List.length_cons, List.length_erase_of_mem hi]
      omega
    refine hit_transfer (a := fun s z => Commutator.directional e i (A ∘ q s) (X s z))
      (R := fun s => discount (P.μ s) i t) (h.projected_control Z hlen) ?_ ?_ hB
      (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)
      (fun s => (Slice.positive _ _ _ _ s).le)
      (fun s => (discount_range i t (P.pos s) (P.small s)).1) hratio ?_
    · intro s
      exact (smooth e _ ((Z.contDiff.comp (h.state s)).sub
        (Z.contDiff.comp (h.ref s)))).continuous.comp (h.cont s)
    · intro s
      exact ((Commutator.smooth_rules e).stable i (hA.comp (h.state s))).continuous.comp
        (h.cont s)
    · intro s z
      exact (hd s z).trans (discount_coefficient (P.pos s) (P.lo s z) hB i t)
  · have hr := hflat.relax (v := Selection.adjusted P d N (α.count t) (-3/10))
      (fun s => (hratio s).trans (mul_le_of_le_one_left
        (Slice.positive _ _ _ _ s).le (discount_range i t (P.pos s) (P.small s)).2))
    refine hr.scale hB ?_
    intro s z
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hd s z) (norm_nonneg _)

/-- Restore the exact integer multiplicity from the Leibniz expansion.
The definition of mixed applies the head direction first, so the head
of the shifted list is the original row direction τ. -/
theorem Data.hit_count (h : Data m P d N e t X q r K C)
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) (hα : α.length = N)
    (hN : 2 * s₀ d ≤ (N : ℝ)) (hi : i ∈ α) (hτ : i = t → τ ≠ t) (hB : 0 ≤ B)
    (hcase :
      (∀ s z, ‖Commutator.directional e i (A ∘ q s) (X s z)‖ ≤
        B * (if i = t then 1 else Real.sqrt (P.J s z))) ∨
      ((∀ s z, ‖Commutator.directional e i (A ∘ q s) (X s z)‖ ≤ B) ∧
        Control m (Selection.flat P)
          (Slice.weight P d (Exchange.shift i τ α).length ((Exchange.shift i τ α).count t))
          (fun s z => mixed e (Exchange.shift i τ α) ((Z ∘ q s) - (Z ∘ r s)) (X s z)))) :
    Control m (Selection.flat P) (Selection.adjusted P d N (α.count t) (-3/10))
      (fun s z => Commutator.oneDirection (Commutator.directional e) α
        (A ∘ q s) (Commutator.directional e τ ((Z ∘ q s) - (Z ∘ r s))) i (X s z)) := by
  refine (h.hit hA Z hα hN hi hτ hB hcase).scale (Nat.cast_nonneg (α.count i)) ?_
  intro s z
  rw [Commutator.oneDirection, Pi.smul_apply, nsmul_eq_mul, norm_mul,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  exact le_rfl

end
end Cusp.Composition

