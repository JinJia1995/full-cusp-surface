import FullCuspPeriodic

/-!
# Extrapolation from the negative nodes −1, …, −13 to the positive point 1

The Lagrange basis at node −(i+1) has value (−1)^i (i+1) (14 choose i+2)
at the target 1. We check its thirteen moments by exact arithmetic.
-/

namespace Cusp.FullMixed
noncomputable section

def weight : Fin 13 → ℝ :=
  ![91, -728, 3003, -8008, 15015, -20592, 21021, -16016, 9009, -3640, 1001, -168, 13]

set_option maxHeartbeats 2500000 in
theorem weight_moment (k : ℕ) (hk : k ≤ 12) :
    ∑ i : Fin 13, weight i * (-((i.val:ℝ)+1))^k = 1 := by
  interval_cases k <;> norm_num [Fin.sum_univ_succ, weight]

end
end Cusp.FullMixed

#print axioms Cusp.FullMixed.weight_moment
