import PrefixLimit

namespace Cusp.StripNorm

open Set Filter MeasureTheory Chain SimpleWave Strip
open scoped Topology ContDiff

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype κ] [DecidableEq κ]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ} {x : D}
  {ax : Axes e t a y θ l lo up R}
  {aux : Reg.Region e t (Axes.origin e t) ax.L E k N L}
  {μ : Measure (ℝ × Icc lo up)} {data V : D → E}
  {T : ℝ} {W : ℕ → D → E} {sub : ℕ → ℕ}

theorem LocalJets.subseq_actual (j : LocalJets W x) (hs : StrictMono sub) :
    LocalJets (W ∘ sub) x := by
  obtain ⟨s,ho,hx,sm,U,J,hU,hJ⟩ := j
  refine ⟨s,ho,hx,hs.tendsto_atTop.eventually sm,U,J,?_,?_⟩
  · rw [Metric.tendstoUniformlyOn_iff] at hU ⊢
    exact fun ε hε => hs.tendsto_atTop.eventually (hU ε hε)
  · rw [Metric.tendstoUniformlyOn_iff] at hJ ⊢
    exact fun ε hε => hs.tendsto_atTop.eventually (hJ ε hε)

theorem ClassicalLimit.subseq_actual (sol : ClassicalLimit ax aux μ data W T V)
    (jets : ∀ x, θ x ∈ Ioo 0 T → LocalJets W x) (hs : StrictMono sub) :
    ClassicalLimit ax aux μ data (W ∘ sub) T V := by
  have val (x : D) (hx : θ x ∈ Ico 0 T) := (sol.values x hx).comp hs.tendsto_atTop
  refine ⟨sol.trace,sol.per,sol.continuous,sol.regular,sol.phys,sol.initial.subseq hs,val,?_⟩
  intro x hx p hp d
  have same : limitField (W ∘ sub) =ᶠ[𝓝 x] V := by
    filter_upwards [(θ.continuous.tendsto x).eventually (Ioo_mem_nhds hx.1 hx.2)] with q hq
    exact (val q ⟨hq.1.le,hq.2⟩).limUnder_eq
  have lim := ((jets x hx).subseq_actual hs).regular.2.2 p hp d
  rwa [same.fderiv_eq] at lim

end Cusp.StripNorm

#print axioms Cusp.StripNorm.ClassicalLimit.subseq_actual
