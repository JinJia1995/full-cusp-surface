import MHDFourCusp.OrderScalarPair

/-!
# Without longitudinal velocity the fast wave of each sign must come first
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {P : ℝ → ℝ} {a τ : Family → ℝ} {i j : Family}

theorem pressure_slope (h : PlaneProfile (pair P 0)) (i : Family) (x : ℝ) :
    compression (background 1) (pair P 0) i x = weight i * (i.sign * deriv P x) := by
  have hp : ContDiff ℝ ∞ P := (coord p).contDiff.comp h.1
  rw [pair_slope (V := 0) hp (contDiff_const (c := (0:ℝ)))]
  simp [scalarSlope,row]

theorem same_direction (h : InitialTest (background 1) (pair P 0) a τ)
    (same : i.sign = j.sign) (fast : j.branch < i.branch) :
    a i = a j ∧ rate 1 (pair P 0) j < rate 1 (pair P 0) i ∧ τ i < τ j := by
  have wi := weight_pos i
  have wj := weight_pos j
  have gt : weight j < weight i := by unfold weight; linarith only [fast]
  have eq : a i = a j := by
    by_contra he
    have hi := h.strict i _ (Ne.symm he)
    have hj := h.strict j _ he
    rw [pressure_slope h.profile,pressure_slope h.profile,same] at hi
    rw [pressure_slope h.profile,pressure_slope h.profile] at hj
    exact (lt_of_mul_lt_mul_left hi wi.le).asymm (lt_of_mul_lt_mul_left hj wj.le)
  have neg := h.negative j
  have lt : compression (background 1) (pair P 0) i (a i) <
      compression (background 1) (pair P 0) j (a j) := by
    rw [pressure_slope h.profile,pressure_slope h.profile,same,eq]
    rw [pressure_slope h.profile] at neg
    have hn : j.sign * deriv P (a j) < 0 := by
      exact lt_of_not_ge fun e => (not_le.mpr neg) (mul_nonneg wj.le e)
    exact mul_lt_mul_of_neg_right gt hn
  refine ⟨eq,?_,?_⟩
  · rw [rate_at (a := a) i (h.strict i),rate_at (a := a) j (h.strict j)]
    exact neg_lt_neg lt
  · rw [h.time i,h.time j]
    exact one_div_lt_one_div_of_lt (neg_pos.mpr neg) (neg_lt_neg lt)

theorem pressure_only (h : InitialTest (background 1) (pair P 0) a τ) :
    (a .leftFast = a .leftSlow ∧ rate 1 (pair P 0) .leftSlow < rate 1 (pair P 0) .leftFast ∧
      τ .leftFast < τ .leftSlow) ∧
    (a .rightFast = a .rightSlow ∧ rate 1 (pair P 0) .rightSlow < rate 1 (pair P 0) .rightFast ∧
      τ .rightFast < τ .rightSlow) :=
  ⟨same_direction h rfl (by norm_num [Family.branch]),
    same_direction h rfl (by norm_num [Family.branch])⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.pressure_slope
#print axioms MHDFourCusp.MHD.General.Prescribed.same_direction
#print axioms MHDFourCusp.MHD.General.Prescribed.pressure_only
