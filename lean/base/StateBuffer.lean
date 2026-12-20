import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Uniform neighborhoods of plane states and modified data

The profile is constant on each of the two tails, so its entire range
is compact. The modification takes values on the segments joining these
states to the central state. Compactness of this family of segments
allows one radius for the full range of the cutoff parameter.
-/
namespace Cusp.Reg
open Set

theorem compact_gap {E : Type*} [PseudoMetricSpace E] {H Ω : Set E}
    (hH : IsCompact H) (hΩ : IsOpen Ω) (sub : H ⊆ Ω) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ H, Metric.closedBall y δ ⊆ Ω := by
  obtain ⟨δ,hδ,within⟩ := hH.exists_cthickening_subset_open hΩ sub
  exact ⟨δ,hδ,fun _ hy => (Metric.closedBall_subset_cthickening hy δ).trans within⟩

theorem stationary_range_compact {E : Type*} [TopologicalSpace E] {f : ℝ → E}
    (hf : Continuous f)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y) :
    IsCompact (range f) := by
  obtain ⟨r,flat⟩ := stationary
  have width := neg_le_self (abs_nonneg r)
  have eq : range f = f '' Icc (-|r|) |r| := by
    apply Subset.antisymm _ (image_subset_range _ _)
    rintro _ ⟨x,rfl⟩
    rcases le_or_gt x (-|r|) with left | left
    · have h := neg_le_neg (le_abs_self r)
      exact ⟨_,left_mem_Icc.mpr width,flat _ _ (Or.inr ⟨h,left.trans h⟩)⟩
    rcases le_or_gt |r| x with right | right
    · have h := le_abs_self r
      exact ⟨_,right_mem_Icc.mpr width,flat _ _ (Or.inl ⟨h,h.trans right⟩)⟩
    exact ⟨x,⟨left.le,right.le⟩,rfl⟩
  rw [eq]
  exact isCompact_Icc.image hf

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℝ → E} {x₀ : ℝ} {Ω W : Set E}

theorem segment_buffer (hf : Continuous f)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    (hΩ : IsOpen Ω)
    (inside : ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, f x₀ + u • (f q - f x₀) ∈ Ω) :
    ∃ H : Set E, IsCompact H ∧ H ⊆ Ω ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ q, ∀ u ∈ Icc (0 : ℝ) 1, Metric.closedBall (f x₀ + u • (f q - f x₀)) δ ⊆ H := by
  letI := FiniteDimensional.proper ℝ E
  let F := fun z : E × ℝ => f x₀ + z.2 • (z.1 - f x₀)
  have cont : Continuous F :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  let K := F '' (range f ×ˢ Icc (0 : ℝ) 1)
  have compact : IsCompact K :=
    ((stationary_range_compact hf stationary).prod isCompact_Icc).image cont
  have sub : K ⊆ Ω := by
    rintro _ ⟨⟨y,u⟩,⟨⟨q,rfl⟩,hu⟩,rfl⟩
    exact inside q u hu
  obtain ⟨δ,hδ,within⟩ := compact.exists_cthickening_subset_open hΩ sub
  refine ⟨Metric.cthickening δ K,compact.cthickening,within,δ,hδ,?_⟩
  intro q u hu
  have mem : f x₀ + u • (f q - f x₀) ∈ K := ⟨(f q,u),⟨mem_range_self q,hu⟩,rfl⟩
  exact Metric.closedBall_subset_cthickening mem δ

theorem plane_buffer (hf : Continuous f)
    (stationary : ∃ r : ℝ, ∀ x y : ℝ, (r ≤ x ∧ r ≤ y) ∨ (x ≤ -r ∧ y ≤ -r) → f x = f y)
    {gap : ℝ} (pos : 0 < gap) (inside : ∀ q, Metric.closedBall (f q) gap ⊆ W) :
    ∃ H : Set E, IsCompact H ∧ H ⊆ interior W ∧
      ∀ q, Metric.closedBall (f q) (gap/2) ⊆ H := by
  letI := FiniteDimensional.proper ℝ E
  have compact := stationary_range_compact hf stationary
  refine ⟨Metric.cthickening (gap/2) (range f),compact.cthickening,?_,
    fun q => Metric.closedBall_subset_cthickening (mem_range_self q) _⟩
  rw [compact.cthickening_eq_biUnion_closedBall (half_pos pos).le]
  refine iUnion₂_subset ?_
  rintro _ ⟨q,rfl⟩
  refine (Metric.closedBall_subset_ball (half_lt_self pos)).trans ?_
  have sub := interior_mono (Metric.ball_subset_closedBall.trans (inside q))
  rwa [Metric.isOpen_ball.interior_eq] at sub

end Cusp.Reg
