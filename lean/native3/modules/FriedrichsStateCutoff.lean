import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

namespace Cusp.LocalConstruction
open Set Filter
open scoped ContDiff Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A smooth cutoff equal to one on a closed inner set with precisely
the prescribed open support. -/
theorem exists_state_cutoff {K V : Set E} (hK : IsClosed K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ χ : E → ℝ, Function.support χ = V ∧ ContDiff ℝ ∞ χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ x ∈ K, χ x = 1) := by
  obtain ⟨f, hf, hfD, hfI⟩ := hV.exists_smooth_support_eq
  obtain ⟨g, hg, hgD, hgI⟩ := hK.isOpen_compl.exists_smooth_support_eq
  have hf₀ (x : E) : 0 ≤ f x := (hfI (mem_range_self x)).1
  have hg₀ (x : E) : 0 ≤ g x := (hgI (mem_range_self x)).1
  have hpos (x : E) : 0 < f x + g x := by
    by_cases hx : x ∈ V
    · have h : f x ≠ 0 := by simpa only [← hf, Function.mem_support] using hx
      exact add_pos_of_pos_of_nonneg (lt_of_le_of_ne (hf₀ x) h.symm) (hg₀ x)
    · have hy : x ∈ Kᶜ := fun h => hx (hKV h)
      have h : g x ≠ 0 := by simpa only [← hg, Function.mem_support] using hy
      exact add_pos_of_nonneg_of_pos (hf₀ x) (lt_of_le_of_ne (hg₀ x) h.symm)
  refine ⟨fun x => f x / (f x + g x), ?_, hfD.div (hfD.add hgD) (fun x => (hpos x).ne'),
    fun x => ⟨div_nonneg (hf₀ x) (hpos x).le, (div_le_one (hpos x)).2 (le_add_of_nonneg_right (hg₀ x))⟩, ?_⟩
  · ext x
    change f x / (f x + g x) ≠ 0 ↔ x ∈ V
    rw [ne_eq, div_eq_zero_iff, or_iff_left (hpos x).ne']
    exact hf ▸ Iff.rfl
  · intro x hx
    have hz : g x = 0 := by
      by_contra h
      exact (hg ▸ h : x ∈ Kᶜ) hx
    change f x / (f x + g x) = 1
    rw [hz, add_zero, div_self]
    exact fun h => (show x ∈ Function.support f from hf.symm ▸ hKV hx) h

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.exists_state_cutoff
