import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas

namespace Cusp.LocalConstruction
open Filter
open scoped Topology

/-- A common coercivity bound transfers continuity from a full weighted
energy and its cutoffs to an unweighted full energy. Tail smallness is
needed only at the reference time. -/
theorem continuousWithinAt_of_coercive_tails
    {X I : Type*} [TopologicalSpace X] {s : Set X} {x₀ : X} (hx : x₀ ∈ s)
    (u v : X → ℝ) (uK vK : I → X → ℝ) {c : ℝ} (hc : 0 < c)
    (hv : ContinuousWithinAt v s x₀)
    (huK : ∀ i, ContinuousWithinAt (uK i) s x₀)
    (hvK : ∀ i, ContinuousWithinAt (vK i) s x₀)
    (hco : ∀ i x, x ∈ s → 0 ≤ u x - uK i x ∧ c * (u x - uK i x) ≤ v x - vK i x)
    (hsmall : ∀ δ > (0 : ℝ), ∃ i, v x₀ - vK i x₀ < δ) :
    ContinuousWithinAt u s x₀ := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i, hi⟩ := hsmall (c*ε/8) (by positivity)
  have h₁ := Metric.tendsto_nhds.mp ((hv.sub (hvK i)).tendsto) (c*ε/8) (by positivity)
  have h₂ := Metric.tendsto_nhds.mp ((huK i).tendsto) (ε/2) (by positivity)
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with x hvx hux hxs
  rw [Real.dist_eq] at hvx hux ⊢
  have hp := (le_abs_self ((v x - vK i x) - (v x₀ - vK i x₀))).trans_lt hvx
  have hv' : v x - vK i x < c*ε/4 := by linarith
  have hx₁ : |u x - uK i x| < ε/4 := by
    rw [abs_of_nonneg (hco i x hxs).1]
    apply lt_of_mul_lt_mul_left _ hc.le
    have h := (hco i x hxs).2.trans_lt hv'
    convert h using 1; ring
  have hx₂ : |u x₀ - uK i x₀| < ε/4 := by
    rw [abs_of_nonneg (hco i x₀ hx).1]
    have h := (hco i x₀ hx).2.trans_lt hi
    apply lt_of_mul_lt_mul_left _ hc.le
    nlinarith
  calc
    _ = |(u x - uK i x) + (uK i x - uK i x₀) + -(u x₀ - uK i x₀)| := by
      congr 1
      ring
    _ ≤ |u x - uK i x| + |uK i x - uK i x₀| + |u x₀ - uK i x₀| := by
      exact (abs_add_le _ _).trans (by rw [abs_neg]; gcongr; exact abs_add_le _ _)
    _ < _ := by linarith

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.continuousWithinAt_of_coercive_tails
