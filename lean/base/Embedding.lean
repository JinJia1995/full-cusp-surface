import Selection
import FaadiBruno

/-!
# Spatial embedding for the factors of a mixed derivative

The additional directions used for embedding come after the original
mixed derivative. They have no time slots. In particular, the energy
already controls each term of the embedding inequality as long as the
original order plus the spatial Sobolev order does not exceed N.

The analytic input is the unweighted spatial embedding inequality on
the slice. Its right hand side contains actual spatial derivatives of
the vector field. All powers of μ and the constant used by the product
selection argument are derived below.
-/

namespace Cusp.Embedding
noncomputable section
open MeasureTheory Weights Exchange Slice
open scoped ContDiff

variable {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A suffix differentiates the result of the original word. -/
theorem mixed_append (e : ι → E) (α β : List ι) (f : E → F) :
    Chain.mixed e (α ++ β) f = Chain.mixed e β (Chain.mixed e α f) := by
  induction α generalizing f with
  | nil => rfl
  | cons i α ih =>
    rw [List.cons_append, Chain.mixed_cons, Chain.mixed_cons, ih]

theorem mixed_smooth (e : ι → E) (α : List ι) {f : E → F} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (Chain.mixed e α f) := by
  induction α generalizing f with
  | nil => exact hf
  | cons i α ih =>
    rw [Chain.mixed_cons]
    exact ih ((contDiff_infty_iff_fderiv.mp hf).2.clm_apply contDiff_const)

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ}
  [DecidableEq ι] {t : ι} {e : ι → E} {X : T → Ω → E}
  {q r u : T → E → F} {B : Finset (List ι)} {A L D C : ℝ}

/-- A controls the weighted square integrals, L the low derivatives and
D the spatial embedding. All three constants are uniform in the slice s.
Only the spatial suffixes in the finite set B occur in the embedding. -/
structure Estimates (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (t : ι)
    (e : ι → E) (X : T → Ω → E) (u : T → E → F)
    (B : Finset (List ι)) (A L D : ℝ) : Prop where
  chart : ∀ s, Continuous (X s)
  energy_nonneg : 0 ≤ A
  embedding_nonneg : 0 ≤ D
  spatial : ∀ β ∈ B, t ∉ β
  order : ∀ β ∈ B, β.length ≤ sob d
  energy : ∀ α : List ι, α.length ≤ N → ∀ s,
    Slice.weight P d α.length (α.count t) s *
      size m (P.J s) (fun z => Chain.mixed e α (u s) (X s z)) ≤ A * P.F s
  low : ∀ α : List ι, α.length < 7 * sob d → ∀ s z,
    ‖Chain.mixed e α (u s) (X s z)‖ ≤ L
  embedding : ∀ α : List ι, 7 * sob d ≤ α.length → α.length + sob d ≤ N → ∀ s z,
    ‖Chain.mixed e α (u s) (X s z)‖ ≤
      D * ∑ β ∈ B, size m 1 (fun y => Chain.mixed e β (Chain.mixed e α (u s)) (X s y))

/-- This is the common constant required for the three fields of Factors. -/
def constant (B : Finset (List ι)) (A L D : ℝ) :=
  max A (max L (D * B.card * A))

/-- The estimates apply to the perturbation itself. The two fields need
to be smooth to rewrite its derivatives as differences of derivatives. -/
def Difference (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (t : ι)
    (e : ι → E) (X : T → Ω → E) (q r : T → E → F) (C : ℝ) : Prop :=
  (∀ s, ContDiff ℝ ∞ (q s)) ∧ (∀ s, ContDiff ℝ ∞ (r s)) ∧
    ∃ B A L D, Estimates m P d N t e X (fun s => q s - r s) B A L D ∧ constant B A L D ≤ C

theorem Estimates.difference
    (h : Estimates m P d N t e X (fun s => q s - r s) B A L D)
    (hq : ∀ s, ContDiff ℝ ∞ (q s)) (hr : ∀ s, ContDiff ℝ ∞ (r s)) :
    Difference m P d N t e X q r (constant B A L D) :=
  ⟨hq, hr, B, A, L, D, h, le_rfl⟩

/-- For every term of the embedding sum the actual derivative index is
α ++ β. Its order is the sum of the two lengths, with unchanged time count. -/
theorem Estimates.suffix (h : Estimates m P d N t e X u B A L D)
    (α : List ι) (hn : α.length + sob d ≤ N) (s : T) (β : List ι) (hβ : β ∈ B) :
    ρ (P.μ s) (s₀ d) ((α.length : ℝ) + β.length) (α.count t) *
      size m (P.J s) (fun z => ‖Chain.mixed e β (Chain.mixed e α (u s)) (X s z)‖) ≤
      A * P.F s := by
  have hlen : (α ++ β).length ≤ N := by
    rw [List.length_append]
    exact (Nat.add_le_add_left (h.order β hβ) _).trans hn
  have hv := h.energy (α ++ β) hlen s
  rw [Slice.weight, List.length_append, List.count_append,
    List.count_eq_zero_of_not_mem (h.spatial β hβ), Nat.add_zero, Nat.cast_add,
    mixed_append] at hv
  simpa only [size, norm_norm] using hv

variable [BorelSpace Ω] [CompactSpace Ω] [IsFiniteMeasure m]

/-- Freeze the evaluation point before applying the essential bound.
This gives a pointwise conclusion from a pointwise embedding inequality
without assuming the measure has full support. When m is zero the right
side of the embedding inequality is zero already. -/
theorem Estimates.pointwise (h : Estimates m P d N t e X u B A L D)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (α : List ι) (ha : 7 * sob d ≤ α.length)
    (hn : α.length + sob d ≤ N) (s : T) (z : Ω) :
    ‖Chain.mixed e α (u s) (X s z)‖ ≤ D * B.card * (A * P.F s) *
      P.μ s ^ (-(b (s₀ d) ((α.length : ℝ) + sob d) (α.count t) + 1/2)) := by
  let v := fun (β : List ι) (y : Ω) =>
    ‖Chain.mixed e β (Chain.mixed e α (u s)) (X s y)‖
  have cv (β : List ι) : Continuous (v β) :=
    ((mixed_smooth e β (mixed_smooth e α (hu s))).continuous.comp (h.chart s)).norm
  have he : ‖Chain.mixed e α (u s) (X s z)‖ ≤ D * ∑ β ∈ B, size m 1 (v β) := by
    simpa only [v, size, norm_norm] using h.embedding α ha hn s z
  by_cases hm : m = 0
  · have hz : ‖Chain.mixed e α (u s) (X s z)‖ ≤ 0 := by
      simpa [hm, size] using he
    exact hz.trans (mul_nonneg
      (mul_nonneg (mul_nonneg h.embedding_nonneg (Nat.cast_nonneg _))
        (mul_nonneg h.energy_nonneg (P.nonneg s))) (Real.rpow_pos_of_pos (P.pos s) _).le)
  haveI := ae_neBot.mpr hm
  have hb := Product.spatial_bound (m := m) (g := fun _ => ‖Chain.mixed e α (u s) (X s z)‖)
    (J := P.J s) (s := s₀ d) (a := α.length) (t := α.count t) (r := sob d)
    B v (fun β => β.length) h.embedding_nonneg (P.pos s) (P.small s)
    (Filter.Eventually.of_forall (P.lo s))
    (fun β hβ => Nat.cast_le.mpr (h.order β hβ))
    (fun β _ => (cv β).aemeasurable)
    (fun β _ => int_sq m (P.cont s) (cv β))
    (h.suffix α hn s)
    (Filter.Eventually.of_forall fun _ => by rw [abs_of_nonneg (norm_nonneg _)]; exact he)
  obtain ⟨_, hb'⟩ := hb.exists
  rwa [abs_of_nonneg (norm_nonneg _)] at hb'

/-- All mixed words, including the empty word, now have the estimates
used by the product selection theorem. -/
theorem Estimates.factors (h : Estimates m P d N t e X u B A L D)
    (hu : ∀ s, ContDiff ℝ ∞ (u s)) (hC : constant B A L D ≤ C) :
    Selection.Factors m P d N (@List.length ι) (fun α => α.count t)
      (fun α s z => ‖Chain.mixed e α (u s) (X s z)‖) (fun _ => C) := by
  obtain ⟨hc₁, hc₂⟩ := max_le_iff.mp hC
  obtain ⟨hc₂, hc₃⟩ := max_le_iff.mp hc₂
  refine ⟨fun _ => h.energy_nonneg.trans hc₁, ?_, ?_, ?_, ?_⟩
  · intro α s
    exact ((mixed_smooth e α (hu s)).continuous.comp (h.chart s)).norm
  · intro α hn s
    simpa only [size, norm_norm] using
      (h.energy α hn s).trans (mul_le_mul_of_nonneg_right hc₁ (P.nonneg s))
  · intro α ha s z
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (h.low α ha s z).trans hc₂
  · intro α ha hn s z
    rw [abs_of_nonneg (norm_nonneg _)]
    refine (h.pointwise hu α ha hn s z).trans ?_
    rw [← mul_assoc _ A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc₃ (P.nonneg s))
      (Real.rpow_pos_of_pos (P.pos s) _).le

/-- This is the factor family used in the expansion of a composition
difference. The norm is taken only after differentiating both fields. -/
theorem Difference.bounds (h : Difference m P d N t e X q r C) :
    Selection.Factors m P d N (@List.length ι) (fun α => α.count t)
      (fun α s z => ‖Chain.mixed e α (q s) (X s z) - Chain.mixed e α (r s) (X s z)‖)
      (fun _ => C) := by
  obtain ⟨hq, hr, B, A, L, D, he, hc⟩ := h
  have hf := he.factors (fun s => (hq s).sub (hr s)) hc
  simpa only [fun α s => Chain.mixed_sub e α (hq s) (hr s), Pi.sub_apply] using hf

end
end Cusp.Embedding
