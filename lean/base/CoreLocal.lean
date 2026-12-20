import CoreSource
import LocalRows

/-!
# The central estimate with coefficients defined near the graph

Extend all coefficients from the same open neighborhood of the compact
range. Agreement near each graph value preserves the spatial derivative
in the exceptional product. Agreement at both the solution and the
reference preserves the differentiated source.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain
open scoped ContDiff

variable {T Ω ι τ E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K U : Set F} {C B : ℝ}
  {A : τ → F → ℝ} {f : F → ℝ}

theorem Data.core_all_local (h : Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (ν : τ → ι)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (exceptional : ∀ j, ν j = t → ∀ i, i ≠ t → ∀ β : List ι, β.length + 1 ≤ N →
      Control m P (Slice.weight P d (β.length+1) (β.count t))
        (fun s x => mixed e [i] (A j ∘ q s) (X s x) *
          mixed e (t :: β) ((Z j ∘ q s) - (Z j ∘ r s)) (X s x))) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (source e ν α A Z f (q s) (r s) ∘ X s) ≤ L * P.F s := by
  obtain ⟨A',ha,ea⟩ := Localize.extend_family h.comp hU hKU hA
  obtain ⟨g,hg,hgf⟩ := Localize.extend h.comp hU hKU hf
  have he (j : τ) (hj : ν j = t) (i : ι) (hi : i ≠ t) (β : List ι) (hn : β.length + 1 ≤ N) :
      Control m P (Slice.weight P d (β.length+1) (β.count t))
        (fun s x => mixed e [i] (A' j ∘ q s) (X s x) *
          mixed e (t :: β) ((Z j ∘ q s) - (Z j ∘ r s)) (X s x)) := by
    refine (exceptional j hj i hi β hn).of_eq ?_
    intro s x
    rw [Germ.mixed_congr e [i] (h.state s).continuous.continuousAt (ea j _ (h.here s x))]
  obtain ⟨L,hL,hu⟩ := h.core_all ν ha Z hg hB bg he
  refine ⟨L,hL,fun α hn s => ?_⟩
  have hs : source e ν α A' Z g (q s) (r s) ∘ X s =
      source e ν α A Z f (q s) (r s) ∘ X s := by
    funext x
    exact Germ.source_congr e ν α Z (h.state s).continuous.continuousAt
      (h.ref s).continuous.continuousAt (fun j => ea j _ (h.here s x))
      (fun j => ea j _ (h.there s x)) (hgf _ (h.here s x)) (hgf _ (h.there s x))
  rw [← hs]
  exact hu α hn s

end Cusp.Composition
