import DriftRange
import GraphFirstSize
import SpacingLines

/-!
# A common drift bound on the temporary interval

The reference graph supplies a bound through first order on the closed
interval. The low derivative envelope then controls first derivatives of
the actual graph. The two-sided segments give the square root estimate
independently of the future choice of the central strip.
-/
namespace Cusp.StripNorm.Window
open MeasureTheory Set Frame Chain

variable {ι E κ D Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K W : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ M H j width : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem drift_window (p : NormalRows.Region b K W) (radius : ℝ) (hy : ∀ i, y i ≠ t)
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc t₀ t₁,
      envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius →
      stripSize m μ J d N e t X (q-r) (φ-ψ) τ ≤ 1 →
      ∀ z, ∀ L' : ℝ, L ≤ L' →
        DriftBounds (b.coeff (q (X τ z))) (b.model (q (X τ z)))
          (lines e t a y b q r [] (X τ z)) L' := by
  obtain ⟨B₀,hr⟩ := w.reference_order 1
  obtain ⟨R,_,hJ⟩ := w.spacing_lines radius hj hw seg
  obtain ⟨L,hL,hd⟩ := drift_range e t a y p.compact w.test.regular (radius+B₀) R
  refine ⟨L,hL,?_⟩
  intro τ ht henv hf z
  have hq := w.first_size henv (fun u i => hr [i] (by simp) τ ht u) z
  refine hd q r w.graph _ (w.here τ ht z) hq ?_
  intro i
  rw [Normal.Symbols.coeff_J, w.spacing τ ht z]
  exact hJ (y i) (hy i) ⟨τ,ht,hf,henv⟩ z

end Cusp.StripNorm.Window
