import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import Mathlib.Topology.Sequences
import Mathlib.Tactic

namespace Cusp.TerminalUpgrade

open Set Filter
open scoped Topology

/-- Extract one common, uniformly convergent subsequence for a tuple of graph
components. The target can package the position, state, spacing and their
longitudinal derivatives together. -/
theorem uniform_subseq_of_common_modulus {A E : Type*} [MetricSpace A]
    [CompactSpace A] [MetricSpace E] (F : ℕ → A → E) (K : Set E)
    (hK : IsCompact K) (rangeF : ∀ i z, F i z ∈ K)
    (modulus : ∀ ε > 0, ∃ δ > 0, ∀ i x y, dist x y < δ → dist (F i x) (F i y) < ε) :
    ∃ (φ : ℕ → ℕ) (G : A → E), StrictMono φ ∧ Continuous G ∧
      TendstoUniformly (F ∘ φ) G atTop := by
  have unif : UniformEquicontinuous F := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε he
    obtain ⟨δ,hd,h⟩ := modulus ε he
    exact ⟨δ,hd,fun x y hxy i => h i x y hxy⟩
  have continuous (i : ℕ) : Continuous (F i) :=
    ((unif.equicontinuous).continuous i)
  let f : ℕ → BoundedContinuousFunction A E := fun i => BoundedContinuousFunction.mkOfCompact ⟨F i, continuous i⟩
  have equi : Equicontinuous (fun i : range f => (i.val : A → E)) := by
    intro a
    rw [Metric.equicontinuousAt_iff]
    intro ε he
    obtain ⟨δ,hd,h⟩ := modulus ε he
    refine ⟨δ,hd,?_⟩
    intro y hy i
    obtain ⟨j,hj⟩ := i.prop
    rw [← hj]
    exact h j _ _ (by simpa [dist_comm] using hy)
  have compact := BoundedContinuousFunction.arzela_ascoli K hK (range f)
    (fun h x hh => by obtain ⟨i,rfl⟩ := hh; exact rangeF i x) equi
  obtain ⟨g,_,φ,hφ,hlim⟩ := compact.tendsto_subseq (fun i => subset_closure (mem_range_self i))
  refine ⟨φ,g,hφ,g.continuous,?_⟩
  exact BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim

/-- If each time-dependent graph quantity is extended by holding its terminal
value fixed, a common two-variable modulus persists on a fixed block. -/
theorem clamped_uniform_subseq {A E : Type*} [MetricSpace A] [CompactSpace A] [MetricSpace E]
    {s r : ℝ} (T : ℕ → ℝ) (F : ℕ → ℝ → A → E) (K : Set E) (hK : IsCompact K)
    (hs : ∀ i, s ≤ T i)
    (rangeF : ∀ i t, t ∈ Icc s (T i) → ∀ z, F i t z ∈ K)
    (modulus : ∀ ε > 0, ∃ δ > 0, ∀ i t u, t ∈ Icc s (T i) → u ∈ Icc s (T i) →
      ∀ x y, |t-u| < δ → dist x y < δ → dist (F i t x) (F i u y) < ε) :
    ∃ (φ : ℕ → ℕ) (G : Icc s r × A → E), StrictMono φ ∧ Continuous G ∧
      TendstoUniformly (fun i z => F (φ i) (min z.1.val (T (φ i))) z.2) G atTop := by
  haveI : CompactSpace (Icc s r) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Q := fun (i : ℕ) (z : Icc s r × A) => F i (min z.1.val (T i)) z.2
  have valid (i : ℕ) (z : Icc s r × A) : min z.1.val (T i) ∈ Icc s (T i) :=
    ⟨le_min z.1.prop.1 (hs i), min_le_right _ _⟩
  have time_lip (t u v : ℝ) : |min t v - min u v| ≤ |t-u| := by
    rcases le_total t u with h|h
    · have hh : min t v ≤ min u v := min_le_min_right _ h
      rw [abs_of_nonpos (sub_nonpos.mpr hh),abs_of_nonpos (sub_nonpos.mpr h)]
      by_cases ht : t ≤ v
      · simp only [min_eq_left ht,neg_sub]
        linarith [min_le_left u v]
      · rw [min_eq_right (not_le.mp ht).le,min_eq_right ((not_le.mp ht).le.trans h)]
        linarith
    · have hh : min u v ≤ min t v := min_le_min_right _ h
      rw [abs_of_nonneg (sub_nonneg.mpr hh),abs_of_nonneg (sub_nonneg.mpr h)]
      by_cases hu : u ≤ v
      · rw [min_eq_left hu]
        linarith [min_le_left t v]
      · rw [min_eq_right (not_le.mp hu).le,min_eq_right ((not_le.mp hu).le.trans h)]
        linarith
  exact uniform_subseq_of_common_modulus Q K hK
    (fun i z => rangeF i _ (valid i z) _)
    (fun ε he => by
      obtain ⟨δ,hδ,h⟩ := modulus ε he
      refine ⟨δ,hδ,?_⟩
      intro i x y hx
      rw [Prod.dist_eq,max_lt_iff] at hx
      exact h i _ _ (valid i x) (valid i y) _ _
        ((time_lip _ _ _).trans_lt (by simpa [Real.dist_eq] using hx.1)) hx.2)

end Cusp.TerminalUpgrade

#print axioms Cusp.TerminalUpgrade.uniform_subseq_of_common_modulus
#print axioms Cusp.TerminalUpgrade.clamped_uniform_subseq
