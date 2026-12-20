import TerminalCompactness

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

/-- Joint continuity of a closed graph on a compact time-label block gives
the uniform left trace of all of its label components. -/
theorem uniform_left_trace_of_closed_chart
    {Z E : Type*} [MetricSpace Z] [CompactSpace Z] [MetricSpace E]
    {s T b : ℝ} (hs : s < T) (hb : T ≤ b)
    (G : Icc s b × Z → E) (hg : Continuous G) :
    ∀ ε > 0, ∃ δ > 0, ∀ t ∈ Ioo (T-δ) T,
      ∃ htb : t ∈ Icc s b, ∀ z,
        dist (G (⟨t,htb⟩,z)) (G (⟨T,hs.le,hb⟩,z)) < ε := by
  letI : CompactSpace (Icc s b) := isCompact_iff_compactSpace.mp isCompact_Icc
  have uniform := (Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hg))
  intro ε hε
  obtain ⟨d,hd,h⟩ := uniform ε hε
  let δ := min d (T-s)
  refine ⟨δ,lt_min hd (sub_pos.mpr hs),?_⟩
  intro t ht
  have hts : t ∈ Icc s b := ⟨by
    have le : δ ≤ T-s := min_le_right _ _
    linarith only [ht.1,le],ht.2.le.trans hb⟩
  refine ⟨hts,fun z => h ?_⟩
  rw [Prod.dist_eq,max_lt_iff]
  refine ⟨?_,by simpa only [dist_self] using hd⟩
  change dist t T < d
  rw [Real.dist_eq,abs_of_neg (sub_neg.mpr ht.2)]
  have le : δ ≤ d := min_le_left _ _
  linarith only [ht.1,le]

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.uniform_left_trace_of_closed_chart
