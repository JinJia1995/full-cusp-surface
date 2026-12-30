import MHDFourCusp.FieldFactor

/-!
# Lower and upper sums weighted by exact drops in the pressure
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

variable {l a b : ℝ}

theorem cell_bounds (hl : l ∈ Icc (-1:ℝ) 1) (ha : q ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (ψ a - ψ b)*heightSlope (sample l b) ≤ (∫ x in a..b, integrand l x) ∧
    (∫ x in a..b, integrand l x) ≤ (ψ a - ψ b)*heightSlope (sample l a) := by
  have h := (integrand_cont l).intervalIntegrable a b (μ := volume)
  have hint (c : ℝ) := (height_cont.mul (continuous_const (y := c))).intervalIntegrable
    a b (μ := volume)
  rw [← height_integral,← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  constructor
  · apply intervalIntegral.integral_mono_on hab (hint _) h
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (sample_order hl ⟨ha.trans hx.1,hx.2.trans hb⟩ ⟨ha.trans hab,hb⟩ hx.2)
      (height_nonneg (Bump.q_pos.le.trans (ha.trans hx.1)))
  · apply intervalIntegral.integral_mono_on hab h (hint _)
    intro x hx
    exact mul_le_mul_of_nonneg_left
      (sample_order hl ⟨ha,hab.trans hb⟩ ⟨ha.trans hx.1,hx.2.trans hb⟩ hx.1)
      (height_nonneg (Bump.q_pos.le.trans (ha.trans hx.1)))

def node (j : ℕ) := q+(1-q)*j/16

theorem node_start : node 0 = q := by simp [node]
theorem node_end : node 16 = 1 := by norm_num [node]

theorem node_mono : Monotone node := by
  intro i j h
  unfold node
  have e := sub_nonneg.mpr Bump.q_lt_one.le
  gcongr

def weightedSum (l : ℝ) (s : ℕ) := ∑ n ∈ Finset.range 16,
  (ψ (node n) - ψ (node (n+1))) * heightSlope (sample l (node (n+s)))

theorem bracket (hl : l ∈ Icc (-1:ℝ) 1) :
    weightedSum l 1 ≤ (∫ x in q..1, integrand l x) ∧
    (∫ x in q..1, integrand l x) ≤ weightedSum l 0 := by
  have H (n : ℕ) (hn : n ∈ Finset.range 16) := cell_bounds hl
    (node_start.symm.trans_le (node_mono (Nat.zero_le n)))
    (node_mono (Nat.le_succ n)) ((node_mono (Finset.mem_range.mp hn)).trans_eq node_end)
  have e := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := node) (n := 16)
    (fun _ _ => (integrand_cont l).intervalIntegrable _ _)
  rw [node_start,node_end] at e
  rw [← e]
  exact ⟨Finset.sum_le_sum fun i hi => (H i hi).1,Finset.sum_le_sum fun i hi => (H i hi).2⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.cell_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.node_start
#print axioms MHDFourCusp.MHD.General.SingleBump.node_end
#print axioms MHDFourCusp.MHD.General.SingleBump.node_mono
#print axioms MHDFourCusp.MHD.General.SingleBump.bracket
