import TerminalCompactness

import Mathlib.Topology.UniformSpace.HeineCantor
namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

/-- Uniform convergence, not persistence of individual minimizing
labels, transfers existence of at least one terminal zero. -/
theorem exists_zero_of_uniform_limit {A : Type*} [TopologicalSpace A] [CompactSpace A]
    {F : ℕ → A → ℝ} {G : A → ℝ} (hG : Continuous G)
    (hlim : TendstoUniformly F G atTop)
    (pos : ∀ i a, 0 ≤ F i a)
    (zero : ∀ i, ∃ a, F i a = 0) :
    (∀ a, 0 ≤ G a) ∧ ∃ a, G a = 0 := by
  classical
  have hn (a : A) : 0 ≤ G a := by
    by_cases hg : 0 ≤ G a
    · exact hg
    · have hε : 0 < -G a := by linarith only [lt_of_not_ge hg]
      obtain ⟨i,hi⟩ := (Metric.tendstoUniformly_iff.mp hlim (-G a) hε).exists
      have h := (abs_lt.mp (show |G a - F i a| < -G a from hi a)).1
      linarith only [h,pos i a]
  haveI : Nonempty A := ⟨(zero 0).choose⟩
  obtain ⟨a,_,ha⟩ := isCompact_univ.exists_isMinOn univ_nonempty hG.continuousOn
  have zeroG : G a = 0 := by
    apply le_antisymm _ (hn a)
    by_cases hpos : 0 < G a
    · obtain ⟨i,hi⟩ := (Metric.tendstoUniformly_iff.mp hlim (G a) hpos).exists
      obtain ⟨b,hb⟩ := zero i
      have small := hi b
      rw [hb,Real.dist_eq,sub_zero,abs_of_nonneg (hn b)] at small
      exact (not_lt_of_ge (ha (mem_univ b)) small).elim
    · exact le_of_not_gt hpos
  exact ⟨hn,a,zeroG⟩

/-- Uniform convergence on the fixed product also gives uniform convergence
on moving terminal slices, since the limit is uniformly continuous. -/
theorem uniform_moving_slice {A E : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace E]
    {s r : ℝ} {F : ℕ → Icc s r × A → E} {G : Icc s r × A → E}
    (hG : Continuous G) (hlim : TendstoUniformly F G atTop)
    {τ : ℕ → Icc s r} {T : Icc s r} (ht : Tendsto τ atTop (𝓝 T)) :
    TendstoUniformly (fun i z => F i (τ i,z)) (fun z => G (T,z)) atTop := by
  haveI : CompactSpace (Icc s r) := isCompact_iff_compactSpace.mp isCompact_Icc
  rw [Metric.tendstoUniformly_iff] at hlim ⊢
  intro ε he
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous hG) (ε/2) (by positivity)
  filter_upwards [hlim (ε/2) (by positivity), ht.eventually (Metric.ball_mem_nhds T hδ)]
    with i hi hiT z
  have hdist : dist (τ i,z) (T,z) < δ := by
    rw [Prod.dist_eq,dist_self,max_lt_iff]
    exact ⟨hiT,hδ⟩
  have hclose := hmod hdist
  rw [dist_comm] at hclose
  exact (dist_triangle _ (G (τ i,z)) _).trans_lt
    (by linarith [hi (τ i,z)])

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.exists_zero_of_uniform_limit
#print axioms Cusp.TerminalUpgrade.uniform_moving_slice
