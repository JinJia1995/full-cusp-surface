import ProbeHit
import CoreLocal
import AllRows

/-!
# The principal rows under every test density

The mixed derivative of a reference component has order at most N
because the commuted word has length strictly below N. The reference
bound in the strip setup therefore suffices for these rows.
-/
namespace Cusp.StripNorm.Setup
open MeasureTheory Slice Frame Frozen Chain Weights
open scoped ContDiff Topology

variable {ι E κ D Ω T : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq κ] [Fintype κ] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ f : T → D → ℝ}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ R : ℝ}
  {b : Normal.Symbols ι E} {l : D →L[ℝ] ℝ} {U : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {S : T → Q ι E → LocalEnergy.Form E}

theorem probe_rows (h : Setup m P d N e t X q r f K B L C D₀)
    (p : NormalRows.Region b K W)
    (hc : ∀ s z, AtPoint e t a y b (q s) (r s) (φ s) l (U s) A U₀ (S s) (X s z))
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hj : ∀ i, i ≠ t → ∀ s z, |SpatialHits.Jhit e i (q s) (X s z)| ≤
      R * Real.sqrt (P.J s z)) (Λ : Output ι E →L[ℝ] ℝ) :
    ∃ R' : ℝ, 0 ≤ R' ∧ ∀ α : List κ, α.length < N → ∀ u : Probe m P d N e t X q r,
      Continuous (fun z => Λ (rawMain (rowError (b.coeff (q u.s (X u.s z)))
        (lineData e t a y (q u.s) (r u.s) α (X u.s z))))) ∧
      Slice.weight P d α.length (α.count t) u.s * Exchange.size m u.η
        (fun z => Λ (rawMain (rowError (b.coeff (q u.s (X u.s z)))
          (lineData e t a y (q u.s) (r u.s) α (X u.s z))))) ≤ R' * P.F u.s := by
  have ha (i : Index κ ι E) : ContDiffOn ℝ ∞ (entry b t a y Λ i) W :=
    fun z hz => (entry_smooth t a y Λ i (p.smooth z hz)).contDiffWithinAt
  have hf : ContDiffOn ℝ ∞ (Λ ∘ forcing b) W :=
    fun z hz => (Λ.contDiff.contDiffAt.comp z (forcing_smooth (p.smooth z hz))).contDiffWithinAt
  have hN : 0 < N := by have := h.room; unfold sob at *; omega
  let D₁ := (∑ i : Index κ ι E, ‖component i‖) * C
  have hb (i : Index κ ι E) (β : List κ) (hn : β.length ≤ N) (s : T) (z : Ω) :
      ‖mixed e β (component i ∘ r s) (X s z)‖ ≤ max 0 D₁ :=
    (component_estimate e β (h.ref s) i (h.background β hn s z)).trans (le_max_right _ _)
  obtain ⟨_,hd⟩ := h.probe_data p.compact
  obtain ⟨R',hR,hu⟩ := hd.core_all_local p.domain p.inside Prod.fst ha component hf
    (le_max_left 0 D₁) (fun i β hn u => hb i β (by omega) u.s) (h.probe_hit p hta hy hj Λ)
  refine ⟨R',hR,fun α hn u => ?_⟩
  have he : (fun z => Λ (rawMain (rowError (b.coeff (q u.s (X u.s z)))
      (lineData e t a y (q u.s) (r u.s) α (X u.s z))))) =
      Composition.source e Prod.fst α (entry b t a y Λ) component
        (Λ ∘ forcing b) (q u.s) (r u.s) ∘ X u.s := by
    funext z
    have hp := hc u.s z
    have hw : ∀ᶠ x in 𝓝 (X u.s z), q u.s x ∈ W :=
      (h.field u.s).continuous.continuousAt (p.domain.mem_nhds (p.inside (h.here u.s z)))
    exact (source_eq_principal Λ hp.graph hp.ref
      (solution_germ hp (hw.mono fun _ hx => p.smooth _ hx))
      (reference_germ hp) (fun i => entry_smooth t a y Λ i hp.regular) α).symm
  rw [he]
  exact ⟨hd.source_continuous_local p.domain p.inside Prod.fst ha component hf α u,
    hu α (by omega) u⟩

end Cusp.StripNorm.Setup
