import LabelSource
import UniformFine
import RoughSlice

/-!
# Uniform estimate for the commuted spacing row

The forcing and each entry are smooth throughout the graph range, including
values at zero spacing. We apply the rough commutator estimate on that
range and then identify the result with the spacing row at every point.
-/

namespace Cusp.StripNorm.Frozen
open MeasureTheory Slice Frame Weights Chain
open scoped ContDiff Topology

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {U : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {S : T → Q ι E → LocalEnergy.Form E}

theorem label_slice_le (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hr : ReferenceBounds e t a y b X r N)
    (hψ : ∀ s z, LabelReference e t a b (r s) (ψ s) (X s z)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      Continuous (fun z => (rowError (b.coeff (q s (X s z)))
        (lineData e t a y (q s) (r s) α (X s z))).j) ∧
      Exchange.weight (P.μ s) (s₀ d) t α * Exchange.size m 1
        (fun z => (rowError (b.coeff (q s (X s z)))
          (lineData e t a y (q s) (r s) α (X s z))).j) ≤
        R * (P.μ s) ^ (-(4 : ℝ)/5) * P.F s := by
  have hd := h.data p.compact
  have ha (i : Index κ ι E) : ContDiffOn ℝ ∞ (labelEntry b t a y i) W :=
    fun z hz => (labelEntry_smooth t a y i (p.smooth z hz)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (labelForcing b) W :=
    fun z hz => (labelForcing_smooth (p.smooth z hz)).contDiffWithinAt
  obtain ⟨R₀,h₀⟩ := hr.jet
  let M := (∑ i : Index κ ι E, ‖component i‖) * R₀
  have hg (i : Index κ ι E) (β : List κ) (hn : β.length ≤ N+1) (s : T) (z : Ω) :
      ‖mixed e β (component i ∘ r s) (X s z)‖ ≤ max 0 M :=
    (component_estimate e β (h.ref s) i (h₀ β hn s z)).trans (le_max_right _ _)
  obtain ⟨R,hR,hu⟩ :=
    hd.rough_all_local p.domain p.inside Prod.fst ha component hf (le_max_left 0 M) hg
  refine ⟨R,hR,fun α hn s => ?_⟩
  have he : (fun z => (rowError (b.coeff (q s (X s z)))
      (lineData e t a y (q s) (r s) α (X s z))).j) =
      Composition.source e Prod.fst α (labelEntry b t a y) component (labelForcing b)
        (q s) (r s) ∘ X s := by
    funext z
    have hw : ∀ᶠ x in 𝓝 (X s z), r s x ∈ W :=
      (h.ref s).continuous.continuousAt (p.domain.mem_nhds (p.inside (h.there s z)))
    exact label_eq (hc s z) (h.regular_near p s z) (hw.mono fun _ hx => p.smooth _ hx)
      (hψ s z) α
  rw [he, mul_assoc R]
  exact ⟨hd.source_continuous_local p.domain p.inside Prod.fst ha component hf α s, hu α hn s⟩

end Cusp.StripNorm.Frozen
