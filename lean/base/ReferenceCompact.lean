import UniformValue
import RawEntries
import ProjectedFine

/-!
# Bounds for the fixed reference on the full time interval

Each derivative is bounded on the product of the closed interval and
the spatial domain. The finite set of derivative words then gives a
common bound. Restricting these estimates to admissible times does not
require the set of such times to be closed.
-/

namespace Cusp.StripNorm
open MeasureTheory Set Frame Chain
open scoped ContDiff

variable {κ D F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem mixed_smooth_at (e : κ → D) (α : List κ) {f : D → F} {x : D}
    (hf : ContDiffAt ℝ ∞ f x) : ContDiffAt ℝ ∞ (mixed e α f) x := by
  induction α generalizing f with
  | nil => exact hf
  | cons i α ih =>
    rw [mixed_cons]
    exact ih ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [Fintype κ] [DecidableEq κ]
  {X : ℝ → Ω → D} {t₀ t₁ : ℝ}

/-- Only pointwise smoothness at the chart image is needed. -/
theorem compact_word_bound (e : κ → D) (n : ℕ) (hX : Continuous (Function.uncurry X))
    {f : D → F} (hf : ∀ s ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ ∞ f (X s z)) :
    ∃ L : ℝ, ∀ α : List κ, α.length ≤ n → ∀ s ∈ Icc t₀ t₁, ∀ z,
      ‖mixed e α f (X s z)‖ ≤ L := by
  have hx : Continuous (fun p : Icc t₀ t₁ × Ω => X p.1 p.2) :=
    hX.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc (α : List κ) : Continuous (fun p : Icc t₀ t₁ × Ω => mixed e α f (X p.1 p.2)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (mixed_smooth_at e α (hf p.1 p.1.property p.2)).continuousAt.comp (x := p) hx.continuousAt
  choose C hC using fun α => isCompact_univ.exists_bound_of_continuousOn (hc α).continuousOn
  obtain ⟨L,hL⟩ := ((words κ n).image C).bddAbove
  refine ⟨L,fun α ha s hs z => ?_⟩
  have hl : C α ≤ L := hL (Finset.mem_image_of_mem C (mem_words.mpr ha))
  exact (hC α (⟨s,hs⟩,z) (mem_univ _)).trans hl

namespace Window
open Frozen

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {C M H : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem reference_order (n : ℕ) :
    ∃ L : ℝ, ∀ α : List κ, α.length ≤ n → ∀ s ∈ Icc t₀ t₁, ∀ z,
      ‖mixed e α r (X s z)‖ ≤ L :=
  compact_word_bound e n w.slab.chart (fun _ _ _ => w.ref.contDiffAt)

theorem ref_bound :
    ∃ C₀ : ℝ, ∀ α : List κ, α.length ≤ N → ∀ s ∈ Icc t₀ t₁, ∀ z,
      ‖mixed e α r (X s z)‖ ≤ C₀ :=
  w.reference_order N

variable [FiniteDimensional ℝ E]

theorem reference_coeff (p : NormalRows.Region b K W)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (Λ : Output ι E →L[ℝ] ℝ) :
    ∃ L : ℝ, ∀ α : List κ, α.length = N → ∀ i s, s ∈ Icc t₀ t₁ → ∀ z,
      ‖mixed e α (entry b t a y Λ i ∘ r) (X s z)‖ ≤ L := by
  have hs (i : Index κ ι E) (s : ℝ) (ht : s ∈ Icc t₀ t₁) (z : Ω) :
      ContDiffAt ℝ ∞ (entry b t a y Λ i ∘ r) (X s z) :=
    (entry_smooth t a y Λ i (p.smooth _ (p.inside (there s ht z)))).comp _ w.ref.contDiffAt
  choose Cᵢ hCᵢ using fun i => compact_word_bound e N w.slab.chart (hs i)
  obtain ⟨L,hL⟩ := (Set.finite_range Cᵢ).bddAbove
  exact ⟨L,fun α ha i s ht z => (hCᵢ i α ha.le s ht z).trans (hL ⟨i,rfl⟩)⟩

theorem reference_compact (p : NormalRows.Region b K W)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K) (radius : ℝ) :
    Frozen.ReferenceBounds e t a y b (fun s : w.Admissible radius => X s) (fun _ => r) N := by
  obtain ⟨L,hL⟩ := w.reference_order (N+1)
  refine ⟨⟨L, fun β hβ s z => hL β hβ s s.property.1 z⟩, ?_⟩
  intro Λ
  obtain ⟨R,hR⟩ := w.reference_coeff p there Λ
  exact ⟨R,fun α hα i s z => hR α hα i s s.property.1 z⟩

end Window
end Cusp.StripNorm
