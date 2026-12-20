import UniformRows
import AllMeasure
import LabelSlice

/-!
# The rough estimate for every commuted equation

In the rough estimate the time hit and the linear state term both
remain in the normal equation. We therefore use the principal row
identity before either correction. Only bounds for the reference
derivatives through order N + 1 enter the scalar estimates.
-/

namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen Weights Chain
open scoped ContDiff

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

theorem main_rows (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hr : ReferenceBounds e t a y b X r N) (Λ : Output ι E →L[ℝ] ℝ) :
    RawScalar m P d N t (fun s α z =>
      Λ (rawMain (rowError (b.coeff (q s (X s z))) (lineData e t a y (q s) (r s) α (X s z))))) := by
  have ha (i : Index κ ι E) : ContDiffOn ℝ ∞ (entry b t a y Λ i) W :=
    fun z hz => (entry_smooth t a y Λ i (p.smooth z hz)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (Λ ∘ forcing b) W :=
    fun z hz => (Λ.contDiff.contDiffAt.comp z (forcing_smooth (p.smooth z hz))).contDiffWithinAt
  obtain ⟨R₀,h₀⟩ := hr.jet
  let D₁ := (∑ i : Index κ ι E, ‖component i‖) * R₀
  have hb (i : Index κ ι E) (β : List κ) (hn : β.length ≤ N+1) (s : T) (z : Ω) :
      ‖mixed e β (component i ∘ r s) (X s z)‖ ≤ max 0 D₁ :=
    (component_estimate e β (h.ref s) i (h₀ β hn s z)).trans (le_max_right _ _)
  have hd := h.data p.compact
  obtain ⟨R,hR,hu⟩ := hd.rough_all_local p.domain p.inside Prod.fst ha component hf
    (le_max_left 0 D₁) hb
  refine ⟨R,hR,fun α hn s => ?_⟩
  have he : (fun z => Λ (rawMain (rowError (b.coeff (q s (X s z)))
      (lineData e t a y (q s) (r s) α (X s z))))) =
      Composition.source e Prod.fst α (entry b t a y Λ) component
        (Λ ∘ forcing b) (q s) (r s) ∘ X s := by
    funext z
    have hp := hc s z
    exact (source_eq_principal Λ hp.graph hp.ref (solution_germ hp (h.regular_near p s z))
      (reference_germ hp) (fun i => entry_smooth t a y Λ i hp.regular) α).symm
  dsimp only
  rw [he, mul_assoc R]
  exact ⟨hd.source_continuous_local p.domain p.inside Prod.fst ha component hf α s, hu α hn s⟩

theorem side_rows (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hr : ReferenceBounds e t a y b X r N) (Λ : Output ι E →L[ℝ] ℝ) :
    RawScalar m P d N t (fun s α z =>
      Λ (rawSide (rowError (b.coeff (q s (X s z))) (lineData e t a y (q s) (r s) α (X s z))))) := by
  obtain ⟨R,hR,hu⟩ := rough_slice_le (h.data p.compact) p.domain p.inside p.smooth a y Λ hr.jet
  refine ⟨R,hR,fun α hn s => ?_⟩
  have he : (fun z => Λ (rawSide (rowError (b.coeff (q s (X s z)))
      (lineData e t a y (q s) (r s) α (X s z))))) =
      Composition.source e Prod.fst α (roughEntry b t a y Λ) component
        (Λ ∘ roughForcing b) (q s) (r s) ∘ X s := by
    funext z
    have hp := hc s z
    exact (rough_source_eq_principal Λ hp.graph hp.ref
      (rough_solution_germ hp (h.regular_near p s z)) (rough_reference_germ hp)
      hp.regular α).symm
  dsimp only
  rw [he]
  exact hu α hn s

/-- The same constant controls every slice and every order from zero
through N. The spacing equation uses the label derivative of the
reference position, even at points where the reference spacing vanishes. -/
theorem all_rows (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hr : ReferenceBounds e t a y b X r N)
    (hψ : ∀ s z, LabelReference e t a b (r s) (ψ s) (X s z)) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      Integrable (fun z => rawSquare (rowError (b.coeff (q s (X s z)))
        (lineData e t a y (q s) (r s) α (X s z)))) m ∧
      Exchange.weight (P.μ s) (s₀ d) t α ^ 2 *
        (∫ z, rawSquare (rowError (b.coeff (q s (X s z)))
          (lineData e t a y (q s) (r s) α (X s z))) ∂m) ≤
        Ce * (P.μ s) ^ (-(8 : ℝ)/5) * (P.F s) ^ 2 :=
  all_measure (m := m) (P := P) (d := d) (N := N) (t := t)
    (fun s α z => rowError (b.coeff (q s (X s z))) (lineData e t a y (q s) (r s) α (X s z)))
    (fun i => h.main_rows p hc hr (coord i))
    (fun i => h.side_rows p hc hr (coord i))
    (label_slice_le h p hc hr hψ)

end Cusp.StripNorm.Setup
