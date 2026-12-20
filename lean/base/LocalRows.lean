import Localize
import Germ

/-!
# Composition and differentiated rows with local coefficients

The compact state set lies in an open set where the coefficients are smooth.
We extend them once for all slices and orders. Agreement on neighborhoods
preserves both the differentiated row and the two hypotheses involving
derivatives of its coefficients.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff Topology
noncomputable section

variable {T Ω ι τ E F G : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq ι] [Fintype ι] [Fintype τ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K U : Set F} {C B : ℝ}

/-- Vector-valued composition with a single constant for all derivative words. -/
theorem Data.uniform_local (h : Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) {f : F → G} (hf : ContDiffOn ℝ ∞ f U) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m (P.J s) (fun z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) ≤
          L * P.F s := by
  obtain ⟨g,hg,hgf⟩ := Localize.extend h.comp hU hKU hf
  obtain ⟨L,hL,hu⟩ := h.uniform hg
  refine ⟨L,hL,?_⟩
  intro α hn s
  have he : (fun z => mixed e α ((g ∘ q s) - (g ∘ r s)) (X s z)) =
      (fun z => mixed e α ((f ∘ q s) - (f ∘ r s)) (X s z)) := by
    funext z
    have eq := Localize.along (h.state s).continuous.continuousAt (h.here s z) hgf
    have er := Localize.along (h.ref s).continuous.continuousAt (h.there s z) hgf
    exact (Germ.mixed_eventuallyEq e α (eq.sub er)).eq_of_nhds
  rw [← he]
  exact hu α hn s

variable {A : τ → F → ℝ} {f : F → ℝ}

theorem Data.rough_all_local (h : Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (ν : τ → ι)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length ≤ N → ∀ s,
      Slice.weight P d α.length (α.count t) s *
        Exchange.size m 1 (source e ν α A Z f (q s) (r s) ∘ X s) ≤
          L * (P.μ s ^ (-4/5 : ℝ) * P.F s) := by
  obtain ⟨A',ha,ea⟩ := Localize.extend_family h.comp hU hKU hA
  obtain ⟨g,hg,hgf⟩ := Localize.extend h.comp hU hKU hf
  obtain ⟨L,hL,hu⟩ := h.rough_all ν ha Z hg hB bg
  refine ⟨L,hL,?_⟩
  intro α hn s
  have he : source e ν α A' Z g (q s) (r s) ∘ X s =
      source e ν α A Z f (q s) (r s) ∘ X s := by
    funext z
    exact Germ.source_congr e ν α Z (h.state s).continuous.continuousAt
      (h.ref s).continuous.continuousAt (fun j => ea j _ (h.here s z))
      (fun j => ea j _ (h.there s z)) (hgf _ (h.here s z)) (hgf _ (h.there s z))
  rw [← he]
  exact hu α hn s

/-- The first-derivative alternative and the top reference bound are
imposed on the original coefficient functions. -/
theorem Data.fine_all_local (h : Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (ν : τ → ι)
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) U) (Z : τ → F →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f U) (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (bg : ∀ j (β : List ι), β.length ≤ N+1 → ∀ s x, ‖mixed e β (Z j ∘ r s) (X s x)‖ ≤ B)
    (ba : ∀ α : List ι, α.length = N → ∀ j s x, ‖mixed e α (A j ∘ r s) (X s x)‖ ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : ∀ α : List ι, α.length = N → First m P d e t X q r ν α A Z B)
    (hg : ∀ α : List ι, α.length = N → Geometry m P d e t X q r α πH) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List ι, α.length = N → ∀ s,
      Slice.weight P d N (α.count t) s *
        Exchange.size m 1 (corrected e t ν α A Z f πH (q s) (r s) ∘ X s) ≤
          L * (P.μ s ^ (-3/10 : ℝ) * P.F s) := by
  obtain ⟨A',ha,ea⟩ := Localize.extend_family h.comp hU hKU hA
  obtain ⟨g,hg',hgf⟩ := Localize.extend h.comp hU hKU hf
  have ba' (α : List ι) (hn : α.length = N) (j : τ) (s : T) (z : Ω) :
      ‖mixed e α (A' j ∘ r s) (X s z)‖ ≤ B := by
    rw [Germ.mixed_congr e α (h.ref s).continuous.continuousAt (ea j _ (h.there s z))]
    exact ba α hn j s z
  have hs' (α : List ι) (hn : α.length = N) : First m P d e t X q r ν α A' Z B := by
    intro j i hi ht
    have de (s : T) (z : Ω) : Commutator.directional e i (A' j ∘ q s) (X s z) =
        Commutator.directional e i (A j ∘ q s) (X s z) :=
      Germ.directional_congr e i (h.state s).continuous.continuousAt (ea j _ (h.here s z))
    simp only [de]
    exact hs α hn j i hi ht
  obtain ⟨L,hL,hu⟩ := h.fine_all ν ha Z hg' πH hB bg ba' dz htop hs' hg
  refine ⟨L,hL,?_⟩
  intro α hn s
  have he : corrected e t ν α A' Z g πH (q s) (r s) ∘ X s =
      corrected e t ν α A Z f πH (q s) (r s) ∘ X s := by
    funext z
    exact Germ.corrected_congr e t ν α Z πH (h.state s).continuous.continuousAt
      (h.ref s).continuous.continuousAt (fun j => ea j _ (h.here s z))
      (fun j => ea j _ (h.there s z)) (hgf _ (h.here s z)) (hgf _ (h.there s z))
  rw [← he]
  exact hu α hn s

end
end Cusp.Composition
