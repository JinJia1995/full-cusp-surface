import GraphBound
import Equivalence

/-!
# Uniform comparison constants for the graph columns

The unshifted map PM depends on the state and the slopes alone. We
evaluate the uniform gap at zero spacing while keeping both of these
entries fixed. The upper estimates then follow by compactness from the
explicit majorant of Section 5, evaluated on the original graph.
-/

namespace Cusp.NormalRows.Region

open Frame Normal

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {b : Symbols ι E} {K U : Set (Q ι E)}

/-- Continuity of the majorant uses only the original symbol entries.
The denominator a is a fixed constant throughout K. -/
theorem majorant_continuous (p : Region b K U) (a : ℝ) :
    ContinuousOn (fun z => Equivalence.majorant (b.coeff z) a 1) K := by
  have hs (z : Q ι E) (hz : z ∈ K) := (p.smooth z (p.inside hz)).smooth
  have hm : ContinuousOn (fun z => (b.coeff z).M) K :=
    fun z hz => (hs z hz).M.continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun z => ∑ i, ‖(b.coeff z).C i‖ ^ 2) K :=
    continuousOn_finset_sum _ fun i _ => fun z hz =>
      (((hs z hz).transverse i).continuousAt.norm.pow 2).continuousWithinAt
  have hp : ContinuousOn (fun z => ‖(b.coeff z).P‖) K :=
    fun z hz => (hs z hz).proj.continuousAt.norm.continuousWithinAt
  have hl : ContinuousOn (fun z => ‖(b.coeff z).ℓ‖ ^ 2) K :=
    fun z hz => ((hs z hz).ℓ.continuousAt.norm.pow 2).continuousWithinAt
  have hr : ContinuousOn (fun z => ‖(b.coeff z).R‖ ^ 2) K :=
    fun z hz => ((hs z hz).R.continuousAt.norm.pow 2).continuousWithinAt
  have hv : ContinuousOn (fun z => ‖(b.coeff z).V‖ ^ 2) K :=
    fun z hz => ((hs z hz).V.continuousAt.norm.pow 2).continuousWithinAt
  exact continuousOn_const.sup ((hm.norm.pow 2).sup
    (hc.sup (((hp.div_const a).pow 2).sup ((hp.pow 2).sup
      (hl.sup (hr.sup (hv.sup (continuousOn_const.mul hv))))))))

variable [FiniteDimensional ℝ E]

/-- Setting the spacing to zero leaves P and M unchanged. The new
point only needs the same state and slopes as a point of K. -/
theorem column_lower (p : Region b K U) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ K, Equivalence.Lower (b.coeff z) a := by
  obtain ⟨a, ha, hg⟩ := b.compact_gap_full p.compact
    (fun z hz => p.smooth z (p.inside hz)) p.simple
  refine ⟨a, ha, ?_⟩
  intro z hz
  let w : Q ι E := (z.1, (0, z.2.1.2), z.2.2)
  have hj : (b.coeff w).J = 0 := rfl
  have hsmall : |(b.coeff w).J * (b.coeff w).σ| ≤ a / 2 := by
    rw [hj, zero_mul, abs_zero]
    exact half_pos ha |>.le
  obtain ⟨g, he⟩ := hg w ⟨z, hz, rfl⟩ hsmall
  intro v hv
  rw [← he]
  exact g.lower ⟨v, hv⟩

/-- One pair of constants works on the whole compact set, including
zero spacing. No smallness condition on the shifted matrix is required. -/
theorem column_bounds (p : Region b K U) :
    ∃ a B : ℝ, 0 < a ∧ 1 ≤ B ∧ ∀ z ∈ K, 0 ≤ (b.coeff z).J → (b.coeff z).J ≤ 1 →
      Equivalence.Bounds (b.coeff z) a B ∧ Equivalence.Lower (b.coeff z) a := by
  obtain ⟨a, ha, hl⟩ := p.column_lower
  obtain ⟨B, hB⟩ := p.compact.bddAbove_image (p.majorant_continuous a)
  refine ⟨a, max 1 B, ha, le_max_left _ _, ?_⟩
  intro z hz hj hmax
  have h := Equivalence.majorant_bounds (a := a) hj hmax
  have hb : Equivalence.majorant (b.coeff z) a 1 ≤ max 1 B :=
    (hB ⟨z, hz, rfl⟩).trans (le_max_right _ _)
  exact ⟨⟨le_max_left _ _, h.normal.trans hb, h.transverse.trans hb, h.recover.trans hb,
    h.projection.trans hb, h.label.trans hb, h.polar.trans hb, h.slope.trans hb,
    h.scaled.trans hb⟩, hl z hz⟩

end Cusp.NormalRows.Region
