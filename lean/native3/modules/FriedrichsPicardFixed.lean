import Mathlib.Analysis.ODE.PicardLindelof
namespace Cusp.LocalConstruction
open Set
open scoped NNReal

section Autonomous

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

theorem twoSided_of_ball_lipschitz (F : Y → Y) (u : Y) {K : ℝ≥0} {C : ℝ}
    (hC : 0 ≤ C)
    (hLip : LipschitzOnWith K F (Metric.closedBall u 1))
    (hBound : ∀ v ∈ Metric.closedBall u 1, ‖F v‖ ≤ C) :
    ∃ τ > (0 : ℝ), ∃ U : ℝ → Y, U 0 = u ∧
      ∀ t ∈ Ioo (-τ) τ, HasDerivAt U (F (U t)) t := by
  let τ : ℝ := 1 / (1+C)
  have ht : 0 < τ := one_div_pos.mpr (by linarith)
  have hab : IsPicardLindelof (fun _ : ℝ => F) (-τ) 0 τ u K 1 C := by
    refine ⟨⟨by linarith, ht.le⟩, zero_le_one, (fun _ _ => hLip),
      (fun _ _ => continuousOn_const), (fun _ _ => hBound), ?_⟩
    simp only [sub_zero, zero_sub, neg_neg, max_self]
    change C * (1 / (1+C)) ≤ 1
    have : 0 < 1+C := by linarith
    rw [mul_one_div, div_le_iff₀ this]
    linarith
  obtain ⟨U, hU, hode⟩ := hab.exists_forall_hasDerivWithinAt_Icc_eq u
  refine ⟨τ, ht, U, hU, fun t h => ?_⟩
  exact (hode t ⟨h.1.le, h.2.le⟩).hasDerivAt (Icc_mem_nhds h.1 h.2)

end Autonomous

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.twoSided_of_ball_lipschitz
