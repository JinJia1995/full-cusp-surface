import PlaneCorridor
import WallTransfer

/-!
# The physical label on a regular arc of the reference wave

The trace of the reference solution gives the label as a function of
position. Differentiating the identity on the closed label interval
recovers the slope at both endpoints as well as in the interior.
-/
namespace Cusp.SimpleWave.Reference
open Set Frame Normal FromGraph
open scoped ContDiff

variable {ι : Type} {E κ D : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {b : Symbols ι E} {A : E → E →L[ℝ] E} {f : ℝ → E} {w : ℝ → ℝ}
  {x₀ : ℝ} {K : Set (Q ι E)}

theorem wall_arc (ref : Reference b f w x₀ K) (wave : Datum b A f w x₀)
    {l₁ l₂ s : ℝ} (lt : l₁ < l₂) (inside : ∀ a ∈ Icc l₁ l₂, |a| < 2*ref.r)
    (time : |s-Plane.T w x₀| < 2*ref.r) (pos : ∀ a ∈ Icc l₁ l₂, 0 < deriv (ref.track s) a)
    (e : κ → D) (d : κ) (l : D →L[ℝ] ℝ) (x : D) (V : D → E) (smooth : ContDiff ℝ ∞ V)
    (trace : ∀ a ∈ Icc l₁ l₂, V (x + (ref.track s a-l x) • e d) = f (ref.ξ a)) :
    ref.track s l₁ ≤ ref.track s l₂ ∧
    (∀ p ∈ Icc (ref.track s l₁) (ref.track s l₂), 1 ≤ branchSlope e d l b V x p) ∧
    branchLabel e d l b (f x₀) V x (ref.track s l₁) = l₁ ∧
    branchLabel e d l b (f x₀) V x (ref.track s l₂) = l₂ := by
  let P := branchLabel e d l b (f x₀) V x
  have label (a : ℝ) (ha : a ∈ Icc l₁ l₂) : P (ref.track s a) = a := by
    unfold P branchLabel
    rw [trace a ha]
    exact ref.label a (inside a ha)
  have dt (a : ℝ) (_ : a ∈ Icc l₁ l₂) :
      HasDerivAt (ref.track s) (deriv (ref.track s) a) a :=
    (ref.track_deriv wave s a).differentiableAt.hasDerivAt
  have left := left_mem_Icc.mpr lt.le
  have right := right_mem_Icc.mpr lt.le
  refine ⟨(branch_strict dt pos left right lt).le,?_,label _ left,label _ right⟩
  intro p hp
  obtain ⟨a,ha,rfl⟩ := intermediate_value_Icc lt.le (HasDerivAt.continuousOn dt) hp
  have dp : HasDerivAt P (branchSlope e d l b V x (ref.track s a)) (ref.track s a) :=
    branch_deriv smooth x _
  have inv : HasDerivWithinAt (P ∘ ref.track s) 1 (Icc l₁ l₂) a :=
    (hasDerivAt_id' a).hasDerivWithinAt.congr label (label a ha)
  have reciprocal := UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc lt a ha)
    (dp.comp a (dt a ha)).hasDerivWithinAt inv
  apply le_of_mul_le_mul_right _ (pos a ha)
  rw [one_mul,reciprocal,(ref.track_deriv wave s a).deriv]
  exact (ref.fits s a time (inside a ha)).2.le

end Cusp.SimpleWave.Reference
