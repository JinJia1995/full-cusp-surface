import ReferenceCompact
import SpacingSlope

/-!
# The spatial square root estimate on the chart

The low derivative envelope and the fixed reference control the first
and second graph derivatives. When J is small we restrict the actual
spacing to a two-sided segment. Its values and second derivatives may
be read at periodic representatives in the slice. At all other points
the lower bound on J suffices.
-/
namespace Cusp.StripNorm
open MeasureTheory Set Frame Chain Weights
open scoped ContDiff

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- At a seam only these two quantities have to agree with those
at a representative in the closed cell. -/
def SpacingMatch (e : κ → D) (i : κ) (F : D → ℝ) (x x' : D) : Prop :=
  F x = F x' ∧ mixed e [i,i] F x = mixed e [i,i] F x'

theorem SpacingMatch.of_eq (e : κ → D) (i : κ) (F : D → ℝ) {x x' : D}
    (h : x' = x) : SpacingMatch e i F x x' := by
  subst x'
  exact ⟨rfl, rfl⟩

theorem line_rate_at (e : κ → D) (i : κ) (x : D) {f : D → ℝ}
    (hf : ContDiff ℝ ∞ f) (u : ℝ) :
    HasDerivAt (f ∘ FromGraph.line x (e i))
      (mixed e [i] f (FromGraph.line x (e i) u)) u := by
  have hl : HasDerivAt (FromGraph.line x (e i)) (e i) u := by
    simpa only [one_smul] using ((hasDerivAt_id' u).smul_const (e i)).const_add x
  exact ((contDiff_infty_iff_fderiv.mp hf).1 _).hasFDerivAt.comp_hasDerivAt u hl

namespace Window

variable {ι E Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] [CompactSpace Ω] [Nonempty Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ M H τ radius B₂ j δ : ℝ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

/-- Project the low derivatives of the full graph onto the spacing.
No lower bound on the spacing enters this step. -/
theorem spacing_order_two (henv : envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius)
    (hr : ∀ α : List κ, α.length ≤ 2 → ∀ z, ‖mixed e α r (X τ z)‖ ≤ B₂)
    (α : List κ) (ha : α.length ≤ 2) (z : Ω) :
    |mixed e α (fun v => (q v).2.1.1) (X τ z)| ≤ radius + B₂ := by
  have hn : α.length < 7 * sob d := by unfold sob; omega
  have hu := w.slab.low_iff.mp henv α hn z
  rw [join_mixed e α w.slab.field w.slab.position, mixed_sub e α w.graph w.ref, Pi.sub_apply] at hu
  have hd : ‖mixed e α q (X τ z) - mixed e α r (X τ z)‖ ≤ radius :=
    (norm_fst_le _).trans hu
  let v := mixed e α q (X τ z)
  have hv : ‖v‖ ≤ radius + B₂ := by
    have h := (norm_add_le (v - mixed e α r (X τ z)) (mixed e α r (X τ z))).trans
      (add_le_add hd (hr α ha z))
    rwa [sub_add_cancel] at h
  let P := (ContinuousLinearMap.fst ℝ ℝ (ι → ℝ)).comp (G ι E)
  change |mixed e α (P ∘ q) (X τ z)| ≤ _
  rw [ValuePair.project e α w.graph P, ← Real.norm_eq_abs]
  exact (norm_fst_le v.2.1).trans ((norm_fst_le v.2).trans ((norm_snd_le v).trans hv))

/-- Only points below the threshold j require room in both directions.
The segment is tested using the smooth ambient spacing, even at its ends. -/
theorem spacing_line (ht : τ ∈ Icc t₀ t₁)
    (henv : envelope d e (join (q-r) (φ-ψ)) X τ ≤ radius)
    (hr : ∀ α : List κ, α.length ≤ 2 → ∀ z, ‖mixed e α r (X τ z)‖ ≤ B₂)
    (hj : 0 < j) (hδ : 0 < δ) (i : κ) (z : Ω)
    (seg : J τ z < j → ∀ u ∈ Icc (-δ) δ, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    |SpatialHits.Jhit e i q (X τ z)| ≤
      max ((radius+B₂) / Real.sqrt j) (1/δ + (radius+B₂)*δ) * Real.sqrt (J τ z) := by
  have h1 : |SpatialHits.Jhit e i q (X τ z)| ≤ radius + B₂ :=
    w.spacing_order_two henv hr [i] (by simp) z
  have hQ := (abs_nonneg _).trans h1
  rcases le_or_gt j (J τ z) with hge | hlt
  · have hp := Real.sqrt_pos.mpr hj
    refine h1.trans ?_
    calc
      _ = (radius+B₂) / Real.sqrt j * Real.sqrt j := (div_mul_cancel₀ _ hp.ne').symm
      _ ≤ (radius+B₂) / Real.sqrt j * Real.sqrt (J τ z) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hge) (div_nonneg hQ hp.le)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)
  let p := FromGraph.line (X τ z) (e i)
  let F := fun v => (q v).2.1.1
  have hF : ContDiff ℝ ∞ F := w.graph.snd.fst.fst
  have hG := Composition.smooth e [i] hF
  have hc : F (p 0) = J τ z := by
    rw [show p 0 = X τ z from FromGraph.line_zero _ _]
    exact w.spacing τ ht z
  have hpos (u : ℝ) (hu : u ∈ Icc (-δ) δ) : 0 ≤ F (p u) := by
    obtain ⟨z',hz'⟩ := seg hlt u hu
    have he : F (p u) = F (X τ z') := hz'.1
    rw [he, show F (X τ z') = J τ z' from w.spacing τ ht z']
    exact (w.slab.jpos τ ht z').le
  have hd (u : ℝ) (hu : u ∈ Icc (-δ) δ) :
      HasDerivAt (F ∘ p) (mixed e [i] F (p u)) u ∧
      ∃ v, HasDerivAt (mixed e [i] F ∘ p) v u ∧ |v| ≤ radius+B₂ := by
    refine ⟨line_rate_at e i (X τ z) hF u, mixed e [i,i] F (p u),
      line_rate_at e i (X τ z) hG u, ?_⟩
    obtain ⟨z',hz'⟩ := seg hlt u hu
    rw [show mixed e [i,i] F (p u) = mixed e [i,i] F (X τ z') from hz'.2]
    exact w.spacing_order_two henv hr [i,i] (by simp) z'
  have hu := spacing_slope (f := F ∘ p) (g := mixed e [i] F ∘ p)
    ((w.slab.jpos τ ht z).trans_eq hc.symm) (hc.trans_le (w.slab.upper τ ht z))
    hδ hQ hpos hd
  rw [Function.comp_apply, Function.comp_apply, hc, show p 0 = X τ z from FromGraph.line_zero _ _] at hu
  exact hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

/-- The reference bound is taken once on the whole closed interval.
No compactness of the set of admissible times is needed. -/
theorem spacing_lines (radius : ℝ) (hj : 0 < j) (hδ : 0 < δ)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-δ) δ, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ i, i ≠ t → ∀ s : w.Admissible radius, ∀ z,
      |SpatialHits.Jhit e i q (X s z)| ≤ R * Real.sqrt (J s z) := by
  obtain ⟨B₂,hr⟩ := w.reference_order 2
  let R := max ((radius+B₂) / Real.sqrt j) (1/δ + (radius+B₂)*δ)
  refine ⟨max 0 R, le_max_left _ _, ?_⟩
  intro i hi s z
  exact (w.spacing_line s.property.1 s.property.2.2 (fun α ha => hr α ha s s.property.1)
    hj hδ i z (fun hz => seg s s.property.1 z hz i hi)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _))

end Window
end Cusp.StripNorm
