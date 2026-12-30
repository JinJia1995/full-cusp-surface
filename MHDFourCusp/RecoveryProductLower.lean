import MHDFourCusp.RecoveryProductLowerTerms

/-!
# The unweighted lower row estimate

T may be any common bound for the lower columns without √J. The
separate term carries only the 3/10 power lost in the time exchange.
In particular it has no additional half-power of the minimum spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set
open PressureRows (Chart)
open Hierarchy (sourceSq)

variable {q : Chart} {K : Set Q} {N : ℕ} {m U P T : ℝ} {x : Point} {α : Word}

namespace LowerUniform
variable (l : LowerUniform q.e K N U P) (d : Data q N m U x) (hk : state q x ∈ K)
  (hT : 0 ≤ T) (hjet : ∀ β ∈ Hierarchy.lower N, m ^ power β * ‖jet β (state q) x‖ ≤ T)
  (hα : α ∈ Hierarchy.lower N)
include l d hk hT hjet hα

theorem lower_bound :
    m ^ power α * ‖error α (operator q.e) (forcing q.e) (state q) x‖ ≤
      lowerCost N U P * (T + m ^ (-(3:ℝ)/10) * size q N m x) := by
  have hq := d.lower_tame hjet
  have hc : Tame (N-1) m T P (operator q.e ∘ state q) x :=
    fun β he => l.op d.pos d.small hT d.smooth.packed hk hq β he he
  have he : α.length ≤ N-1 := by have := Hierarchy.below hα;omega
  have hf := (l.rhs d.pos d.small hT d.smooth.packed hk hq α he he).high (lower_pos hα)
  rw [error,lowerCost]
  exact gain_sub (Real.rpow_pos_of_pos d.pos _).le
    (hf.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right d.loss_nonneg) l.pos))
    (d.lower_terms hα hT hjet l.pos hc)

theorem lower_source :
    m ^ (2 * power α) * sourceSq q α x ≤
      16 * lowerCost N U P ^ 2 * (T ^ 2 + m ^ (-(3:ℝ)/5) * density q N m x) := by
  let r := error α (operator q.e) (forcing q.e) (state q) x
  let A := lowerCost N U P
  let Z := m ^ (-(3:ℝ)/10) * size q N m x
  have hz : Z^2 = m ^ (-(3:ℝ)/5) * density q N m x := by
    unfold Z
    rw [mul_pow,sq_weight d.pos.le,d.size_sq]
    ring_nf
  have he : (m ^ power α * ‖r‖)^2 ≤ (A * (T + Z))^2 :=
    pow_le_pow_left₀ (mul_nonneg (Real.rpow_pos_of_pos d.pos _).le (norm_nonneg _))
      (l.lower_bound d hk hT hjet hα) 2
  rw [mul_pow,sq_weight d.pos.le,mul_pow] at he
  have hs : (T + Z)^2 ≤ 2 * (T^2 + Z^2) := by linarith only [sq_nonneg (T-Z)]
  refine (mul_le_mul_of_nonneg_left (raw_square r) (Real.rpow_pos_of_pos d.pos _).le).trans ?_
  rw [mul_left_comm,← hz]
  refine (mul_le_mul_of_nonneg_left
    (he.trans (mul_le_mul_of_nonneg_left hs (sq_nonneg A))) (by norm_num : (0:ℝ) ≤ 8)).trans_eq ?_
  unfold A
  ring

end LowerUniform
end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
