import MHDFourCusp.FieldSize

/-!
# Passing a leading time difference through uniform errors
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {u v a s α β C S ε m distance : ℝ}

/-- Two estimates at possibly different angles. Multiplication by ε
makes the interaction correction an order-ε term. -/
theorem pair_error (he : 0 < ε)
    (hu : |u - (a/ε + α)| ≤ C*ε) (hv : |v - (s/ε + β)| ≤ C*ε) :
    |ε*(u-v) - (a-s+ε*(α-β))| ≤ 2*C*ε^2 := by
  have e := mul_le_mul_of_nonneg_left (abs_sub (u - (a/ε + α)) (v - (s/ε + β))) he.le
  have h : ε*((u - (a/ε + α)) - (v - (s/ε + β))) =
      ε*(u-v) - (a-s+ε*(α-β)) := by field_simp; ring
  rw [← h,abs_mul,abs_of_pos he]
  linarith only [e,mul_le_mul_of_nonneg_left hu he.le,mul_le_mul_of_nonneg_left hv he.le]

theorem leading_error (he : ε ∈ Ioo (0:ℝ) 1) (hc : 0 < C)
    (ha : |α| ≤ S) (hb : |β| ≤ S)
    (hu : |u - (a/ε + α)| ≤ C*ε) (hv : |v - (s/ε + β)| ≤ C*ε) :
    |ε*(u-v) - (a-s)| ≤ 2*(C+S)*ε := by
  have shift := (abs_sub α β).trans (add_le_add ha hb)
  have e := abs_add_le (ε*(u-v) - (a-s+ε*(α-β))) (ε*(α-β))
  rw [sub_add_eq_sub_sub,sub_add_cancel,abs_mul,abs_of_pos he.1] at e
  have es := mul_le_mul_of_nonneg_left shift he.1.le
  have small := mul_le_mul_of_nonneg_right he.2.le (mul_pos hc he.1).le
  have bound := pair_error he.1 hu hv
  rw [sub_add_eq_sub_sub] at bound
  linarith only [e,bound,es,small]

/-- Uniform estimates turn a linear field margin into a strict time gap. -/
theorem resolve (he : 0 < ε) (hm : 0 < m)
    (herr : |ε*(u-v)-(a-s)| ≤ C*ε) (hgap : distance/(16*m) ≤ a-s)
    (h : 32*m*C*ε < distance) : distance/(32*m*ε) < u-v := by
  have e := (abs_le.mp herr).1
  have hd := (div_le_iff₀ (by positivity : 0 < 16*m)).mp hgap
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hd,h,mul_le_mul_of_nonneg_left e hm.le]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.pair_error
#print axioms MHDFourCusp.MHD.General.SingleBump.leading_error
#print axioms MHDFourCusp.MHD.General.SingleBump.resolve
