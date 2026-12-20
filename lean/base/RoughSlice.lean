import RoughGerm
import ProjectedFine

/-!
# Rough estimates for the transverse state and slope rows

The coefficients need only be smooth near the compact graph range.
Local extension preserves the commuted source on every slice. A bound
for the derivatives of the reference through order N + 1 then controls
the fixed coordinate rows appearing in the rough estimate.
-/

namespace Cusp.Composition
open MeasureTheory Slice
open scoped ContDiff

variable {T Ω κ τ D V : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [DecidableEq κ] [Fintype τ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → V} {K W : Set V} {C : ℝ}
  {A : τ → V → ℝ} {f : V → ℝ}

theorem Data.source_continuous_local (h : Data m P d N e t X q r K C)
    (hW : IsOpen W) (hKW : K ⊆ W) (ν : τ → κ)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W) (Z : τ → V →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f W) (α : List κ) (s : T) :
    Continuous (source e ν α A Z f (q s) (r s) ∘ X s) := by
  obtain ⟨A',ha,ea⟩ := Localize.extend_family h.comp hW hKW hA
  obtain ⟨g,hg,eg⟩ := Localize.extend h.comp hW hKW hf
  have he : source e ν α A' Z g (q s) (r s) ∘ X s =
      source e ν α A Z f (q s) (r s) ∘ X s := by
    funext z
    exact Germ.source_congr e ν α Z (h.state s).continuous.continuousAt
      (h.ref s).continuous.continuousAt (fun i => ea i _ (h.here s z))
      (fun i => ea i _ (h.there s z)) (eg _ (h.here s z)) (eg _ (h.there s z))
  rw [← he]
  exact (source_smooth e ν α ha Z hg (h.state s) (h.ref s)).continuous.comp (h.cont s)

end Cusp.Composition

namespace Cusp.StripNorm.Frozen
open MeasureTheory Slice Chain Frame Weights
open scoped ContDiff

variable {T Ω κ ι D E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq κ] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {K W : Set (Q ι E)} {C : ℝ}
  {b : Normal.Symbols ι E}

/-- The same estimate covers order zero and all positive orders through N. -/
theorem rough_slice_le (h : Composition.Data m P d N e t X q r K C)
    (hW : IsOpen W) (hKW : K ⊆ W) (hb : ∀ z ∈ W, b.RegularAt z)
    (a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (bg : ∃ R : ℝ, ∀ β : List κ, β.length ≤ N+1 → ∀ s z, ‖mixed e β (r s) (X s z)‖ ≤ R) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      Continuous (Composition.source e Prod.fst α (roughEntry b t a y L)
        component (L ∘ roughForcing b) (q s) (r s) ∘ X s) ∧
      Exchange.weight (P.μ s) (s₀ d) t α * Exchange.size m 1
        (Composition.source e Prod.fst α (roughEntry b t a y L)
          component (L ∘ roughForcing b) (q s) (r s) ∘ X s) ≤
        R * P.μ s ^ (-(4 : ℝ)/5) * P.F s := by
  have ha (i : Index κ ι E) : ContDiffOn ℝ ∞ (roughEntry b t a y L i) W :=
    fun z hz => (roughEntry_smooth t a y L i (hb z hz)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (L ∘ roughForcing b) W :=
    fun z hz => (L.contDiff.contDiffAt.comp z (roughForcing_smooth (hb z hz))).contDiffWithinAt
  obtain ⟨R₀,h₀⟩ := bg
  let B := (∑ i : Index κ ι E, ‖component i‖) * R₀
  have hr (i : Index κ ι E) (β : List κ) (hn : β.length ≤ N+1) (s : T) (z : Ω) :
      ‖mixed e β (component i ∘ r s) (X s z)‖ ≤ max 0 B :=
    (component_estimate e β (h.ref s) i (h₀ β hn s z)).trans (le_max_right _ _)
  obtain ⟨R,hR,hu⟩ := h.rough_all_local hW hKW Prod.fst ha component hf (le_max_left 0 B) hr
  refine ⟨R,hR,fun α hn s =>
    ⟨h.source_continuous_local hW hKW Prod.fst ha component hf α s, ?_⟩⟩
  rw [mul_assoc R]
  exact hu α hn s

theorem rough_slice (h : Composition.Data m P d N e t X q r K C)
    (hW : IsOpen W) (hKW : K ⊆ W) (hb : ∀ z ∈ W, b.RegularAt z)
    (a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (bg : ∃ R : ℝ, ∀ β : List κ, β.length ≤ N+1 → ∀ s z, ‖mixed e β (r s) (X s z)‖ ≤ R) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length = N → ∀ s,
      Continuous (Composition.source e Prod.fst α (roughEntry b t a y L)
        component (L ∘ roughForcing b) (q s) (r s) ∘ X s) ∧
      Exchange.weight (P.μ s) (s₀ d) t α * Exchange.size m 1
        (Composition.source e Prod.fst α (roughEntry b t a y L)
          component (L ∘ roughForcing b) (q s) (r s) ∘ X s) ≤
        R * P.μ s ^ (-(4 : ℝ)/5) * P.F s := by
  obtain ⟨R,hR,hu⟩ := rough_slice_le h hW hKW hb a y L bg
  exact ⟨R,hR,fun α hn => hu α hn.le⟩

end Cusp.StripNorm.Frozen
