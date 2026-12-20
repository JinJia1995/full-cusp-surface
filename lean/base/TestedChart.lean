import CompactRi
import TestedSquares

/-!
# The tested density along a graph solution

A single compact set controls the geometry, the spectral gap and the
symmetrizer. The scalar η below denotes the entire coefficient of M,
including the small parameter. We first bound its contribution in
the metric of the symmetrizer. The same constants work for every word.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  {α : List κ}
  [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
variable {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}
variable [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
    {a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}
    {S : Q ι E → LocalEnergy.Form E} {η : T → Ω → ℝ} {M H : ℝ}

omit [Fintype ι] [FiniteDimensional ℝ E] in
theorem small_test {A : LocalEnergy.Form E} {D : E →L[ℝ] E} {r : ℝ}
    (hA : ∀ v, Compare H (A v v) (‖v‖ ^ 2))
    (hm : ‖D‖ ^ 2 ≤ M) (hr : r ^ 2 * M * H ^ 2 ≤ 1/4) (v : E) :
    A (r • D v) (r • D v) ≤ A v v / 4 := by
  have hH := zero_le_one.trans (hA v).one
  have hM := (sq_nonneg _).trans hm
  have hv : ‖D v‖ ^ 2 ≤ M * ‖v‖ ^ 2 := by
    have ht := pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm v) 2
    rw [mul_pow] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))
  refine (hA _).forward.trans ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ ≤ H * (r ^ 2 * (M * (H * A v v))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hv.trans (mul_le_mul_of_nonneg_left (hA v).reverse hM)) (sq_nonneg _)) hH
    _ = r ^ 2 * M * H ^ 2 * A v v := by ring
    _ ≤ (1/4) * A v v := mul_le_mul_of_nonneg_right hr (form_nonneg hA v)
    _ = A v v / 4 := by ring

def chartTerm (N : ℕ) (e : κ → D) (X : T → Ω → D) (q r : T → D → Q ι E)
    (φ ψ : T → D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : T → Ω → ℝ)
    (s : T) (α : List κ) (z : Ω) : ℝ :=
  testedDensity N α.length (onSlice b q X s z) (S (q s (X s z))) (η s z)
    (mixed e α (q s - r s) (X s z)) (mixed e α (φ s - ψ s) (X s z))

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Setup.tested (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z))
    (cs : ContinuousOn S K) (hp : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < S x v v)
    (hs : ∀ x ∈ K, ∀ v w, S x v w = S x w v) :
    ∃ M H : ℝ, 1 ≤ M ∧ 1 ≤ H ∧ ∀ η : T → Ω → ℝ, (∀ s, Continuous (η s)) →
      (∀ s z, η s z ^ 2 * M * H ^ 2 ≤ 1/4) → ∀ s (α : List κ),
        Continuous (chartTerm N e X q r φ ψ b S η s α) ∧ ∀ z,
        Compare (testedCost M H) (chartTerm N e X q r φ ψ b S η s α z)
          (term P N e X (fun s => q s - r s) (fun s => φ s - ψ s) α s z) := by
  obtain ⟨δ,M,hδ,hM,hc'⟩ := h.ri_slices p hc
  letI : CompactSpace K := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨H,hH,hform⟩ := form_compare (A := fun x : K => S x.val)
    (continuousOn_iff_continuous_restrict.mp cs) (fun x => hp x x.property)
  refine ⟨M,H,hM,hH,fun η cη hη s α => ?_⟩
  obtain ⟨hw,hr,hl,hri⟩ := hc' s
  have hj (z : Ω) := (P.pos s).trans_le (P.lo s z)
  have hq := (h.field s).continuous.comp (h.energy.chart s)
  have hS : Continuous (fun z => S (q s (X s z))) :=
    cs.comp_continuous hq (h.here s)
  refine ⟨tested_cont N α.length hw hri (P.cont s) (fun z => (hj z).ne') hS (cη s)
    (h.energy.continuous α s)
    ((Composition.smooth e α (h.energy.position s)).continuous.comp (h.energy.chart s)),?_⟩
  intro z
  have hj' : 0 < (onSlice b q X s z).J := by rw [hw.spacing]; exact hj z
  have h1 : (onSlice b q X s z).J ≤ 1 := by rw [hw.spacing]; exact P.hi s z
  have hv := (hc s z).columns (h.field s) (h.ref s) hj'.ne' α
  have hf := hform ⟨_,h.here s z⟩
  unfold term
  rw [← hw.spacing z]
  exact tested_compare N α.length _ _ (hw.bounds z) hδ (hw.lower z) hj' h1
    (hw.unit z) (hw.fixed z) hv.1 hv.2 (hl z) (hr z) hf
    (test_range_of_square hf (hs _ (h.here s z))
      (small_test hf (hw.bounds z).normal (hη s z)))

end
end Cusp.StripNorm
