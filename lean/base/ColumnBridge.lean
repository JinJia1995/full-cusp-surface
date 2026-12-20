import FullBound
import CompactColumns
import ColumnIntegral
import ColumnLabel

/-!
# Comparing the two column choices on the same physical chart

The constants in the comparison can be chosen using the compact
coefficient region alone. The fixed label conditions at all orders
come from the very same chart as the perturbation under the integral.
This comparison concerns the full strip before insertion of a cutoff.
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

def onSlice (b : Normal.Symbols ι E) (q : T → D → Q ι E) (X : T → Ω → D)
    (s : T) (z : Ω) := b.coeff (q s (X s z))

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem Setup.column_slices (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z)) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ∀ s, ColumnSlice (P.J s) (onSlice b q X s) δ M := by
  obtain ⟨δ,M,hδ,hM,hb⟩ := p.column_bounds
  refine ⟨δ,M,hδ,hM,fun s => ?_⟩
  have hj (z : Ω) : 0 < (q s (X s z)).2.1.1 := by
    rw [h.spacing]
    exact (P.pos s).trans_le (P.lo s z)
  have hbounds (z : Ω) := hb _ (h.here s z) (hj z).le
    (show (q s (X s z)).2.1.1 ≤ 1 from (h.spacing s z).trans_le (P.hi s z))
  have hs (z : Ω) := (p.smooth _ (p.inside (h.here s z))).smooth
  have ht := (h.field s).continuous.comp (h.energy.chart s)
  refine ⟨hM,hδ,h.spacing s,?_,?_,?_,?_,fun z => (hbounds z).1,fun z => (hbounds z).2,
    fun z => (hc s z).normalized.self_of_nhds,
    fun z => ((hc s z).fixed (h.field s) (hj z).ne').self_of_nhds⟩
  · apply continuous_iff_continuousAt.mpr
    intro z
    have hv := (hs z).M.continuousAt.comp (x := z) ht.continuousAt
    exact hv
  · intro i
    apply continuous_iff_continuousAt.mpr
    intro z
    have hv := ((hs z).transverse i).continuousAt.comp (x := z) ht.continuousAt
    exact hv
  · apply continuous_iff_continuousAt.mpr
    intro z
    have hv := (hs z).R.continuousAt.comp (x := z) ht.continuousAt
    exact hv
  · exact ht.snd.snd.fst

theorem Setup.columns (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z)) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ s,
      Compare (columnCost M) (columnTotal m P d N e t X (fun s => q s - r s)
        (fun s => φ s - ψ s) (onSlice b q X) s) (P.F s ^ 2) := by
  obtain ⟨δ,M,_,hM,hs⟩ := h.column_slices p hc
  refine ⟨M,hM,fun s => ?_⟩
  have hj (z : Ω) : (q s (X s z)).2.1.1 ≠ 0 := by
    rw [h.spacing]
    exact ((P.pos s).trans_le (P.lo s z)).ne'
  have hv (α : List κ) (z : Ω) := (hc s z).columns (h.field s) (h.ref s) (hj z) α
  exact h.energy.column_total (c := onSlice b q X) s (hs s)
    (fun α _ z => (hv α z).1) (fun α _ z => (hv α z).2)

end
end Cusp.StripNorm
