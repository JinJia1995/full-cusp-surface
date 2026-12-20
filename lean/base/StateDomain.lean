import CauchyTheory
import StateBuffer

/-!
# Restriction to a compact subset of the physical state domain

The coefficient estimates use a compact set, while the Cauchy problem
is posed on an open set. We thicken the set of plane segments and the
projection of the graph states together. The interior of the resulting
compact set contains both sets, and the same local theory applies.
-/
namespace Cusp.Reg
open Set Filter Chain Frame Normal FromGraph SimpleWave Strip StripNorm Entry Weights MeasureTheory
open scoped ContDiff Topology
noncomputable section

variable {D : Type*} {ι κ E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
  {n k N : ℕ} {e : κ → D} {t a : κ} {L : ℝ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {lo up : Point n} {R : ℝ}
  {b : Symbols ι E} {A : E → E →L[ℝ] E}
  {ax : Axes e t a y θ l lo up R}
  {aux : Region e t (Axes.origin e t) ax.L E k N L}
  {s r h v c ν : ℝ} {U V : D → E} {x : D}

variable [Fintype κ] [DecidableEq κ]
  {Ω : Set E} {m : Measure (ℝ × Icc lo up)}
  {base field : D → E} {T : ℝ}


variable [FiniteDimensional ℝ E] {f : ℝ → E} {x₀ : ℝ}

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem compact_states {H : Set E} (ho : IsOpen Ω) (hH : IsCompact H) (sub : H ⊆ Ω)
    (hf : Continuous f)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω) :
    ∃ W : Set E, IsCompact W ∧ W ⊆ Ω ∧ H ⊆ interior W ∧
      ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ interior W := by
  letI := FiniteDimensional.proper ℝ E
  obtain ⟨J,compact,safe,δ,hδ,room⟩ := segment_buffer hf stationary ho inside
  have both := hH.union compact
  obtain ⟨r,hr,within⟩ := both.exists_cthickening_subset_open ho (union_subset sub safe)
  have middle : H ∪ J ⊆ interior (Metric.cthickening r (H ∪ J)) := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Metric.closedBall_mem_nhds z hr)
      (Metric.closedBall_subset_cthickening hz r))
  exact ⟨_,both.cthickening,within,fun _ h => middle (Or.inl h),
    fun q u hu => middle (Or.inr (room q u hu (Metric.mem_closedBall_self hδ.le)))⟩

end
end Cusp.Reg
