import RawEntries
import RawMeasure
import LocalRows

/-!
# One scalar projection of the fine rows on every slice

Smooth extensions on the compact range preserve the corrected source
at every point of a slice. Continuity therefore follows from the three
terms in its definition, without any regularity hypothesis on a family
of jets. The estimate uses the same scalar projection at every order.
-/
namespace Cusp.Composition
open MeasureTheory Slice Chain
open scoped ContDiff

variable {T Ω κ τ D V : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [DecidableEq κ] [Fintype τ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → V} {K W : Set V} {C : ℝ}
  {A : τ → V → ℝ} {f : V → ℝ}

theorem Data.corrected_continuous_local (h : Data m P d N e t X q r K C)
    (hW : IsOpen W) (hKW : K ⊆ W) (ν : τ → κ)
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) W) (Z : τ → V →L[ℝ] ℝ)
    (hf : ContDiffOn ℝ ∞ f W) (πH : V →L[ℝ] V) (α : List κ) (s : T) :
    Continuous (corrected e t ν α A Z f πH (q s) (r s) ∘ X s) := by
  obtain ⟨A',ha,ea⟩ := Localize.extend_family h.comp hW hKW hA
  obtain ⟨g,hg,eg⟩ := Localize.extend h.comp hW hKW hf
  have he : corrected e t ν α A' Z g πH (q s) (r s) ∘ X s =
      corrected e t ν α A Z f πH (q s) (r s) ∘ X s := by
    funext z
    exact Germ.corrected_congr e t ν α Z πH (h.state s).continuous.continuousAt
      (h.ref s).continuous.continuousAt (fun i => ea i _ (h.here s z))
      (fun i => ea i _ (h.there s z)) (eg _ (h.here s z)) (eg _ (h.there s z))
  rw [← he]
  have h₁ := (source_smooth e ν α ha Z hg (h.state s) (h.ref s)).continuous
  have h₂ := timeTerm_continuous e t ν α ha Z (h.state s) (h.ref s)
  have h₃ := limited_continuous e ν α ha Z hg πH (h.state s) (h.ref s)
  exact ((h₁.add h₂).sub h₃).comp (h.cont s)

end Cusp.Composition

namespace Cusp.StripNorm.Frozen
open MeasureTheory Slice Chain Frame Weights
open scoped ContDiff

variable {T Ω κ ι D E : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq κ] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {K W : Set (Q ι E)} {C B : ℝ}
  {b : Normal.Symbols ι E}

/-- A fixed output functional gives one continuous scalar field and
one bound uniform in the word and the slice. -/
theorem fine_slice (h : Composition.Data m P d N e t X q r K C)
    (hW : IsOpen W) (hKW : K ⊆ W) (hb : ∀ z ∈ W, b.RegularAt z)
    (a : κ) (y : ι → κ) (L : Output ι E →L[ℝ] ℝ)
    (j : T → List κ → Ω → TopTest.Jet ι E) (hB : 0 ≤ B)
    (bg : ∀ i : Index κ ι E, ∀ β : List κ, β.length ≤ N+1 → ∀ s z,
      ‖mixed e β (component i ∘ r s) (X s z)‖ ≤ B)
    (ba : ∀ α : List κ, α.length = N → ∀ i s z,
      ‖mixed e α (entry b t a y L i ∘ r s) (X s z)‖ ≤ B)
    (dz : ∀ i : Index κ ι E, ∀ s z, ‖directional e i.1 (component i ∘ q s) (X s z)‖ ≤ B)
    (htop : 2*s₀ d ≤ (N : ℝ))
    (hs : ∀ α : List κ, α.length = N →
      Composition.First m P d e t X q r Prod.fst α (entry b t a y L) component B)
    (hg : ∀ α : List κ, α.length = N → Composition.Geometry m P d e t X q r α (πH ι E))
    (heq : ∀ α : List κ, α.length = N → ∀ s z,
      L (pack (j s α z)) = Composition.corrected e t Prod.fst α (entry b t a y L)
        component (L ∘ forcing b) (πH ι E) (q s) (r s) (X s z)) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length = N → ∀ s,
      Continuous (fun z => L (pack (j s α z))) ∧
      Exchange.weight (P.μ s) (s₀ d) t α * Exchange.size m 1 (fun z => L (pack (j s α z))) ≤
        R * P.μ s ^ (-(3 : ℝ)/10) * P.F s := by
  have ha (i : Index κ ι E) : ContDiffOn ℝ ∞ (entry b t a y L i) W :=
    fun z hz => (entry_smooth t a y L i (hb z hz)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (L ∘ forcing b) W :=
    fun z hz => (L.contDiff.contDiffAt.comp z (forcing_smooth (hb z hz))).contDiffWithinAt
  obtain ⟨R,hR,hu⟩ := h.fine_all_local hW hKW Prod.fst ha component hf (πH ι E) hB
    bg ba dz htop hs hg
  refine ⟨R,hR,?_⟩
  intro α hn s
  have he : (fun z => L (pack (j s α z))) =
      Composition.corrected e t Prod.fst α (entry b t a y L) component (L ∘ forcing b)
        (πH ι E) (q s) (r s) ∘ X s :=
    funext (heq α hn s)
  rw [he]
  refine ⟨h.corrected_continuous_local hW hKW Prod.fst ha component hf (πH ι E) α s, ?_⟩
  rw [Exchange.weight, hn, mul_assoc R]
  exact hu α hn s

end Cusp.StripNorm.Frozen
