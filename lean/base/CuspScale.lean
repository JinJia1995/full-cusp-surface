import FiberShape

/-!
# The gradient scale in physical coordinates

Write r for the distance in labels, t for the remaining time and x for
the distance in physical space. The lower cubic bound controls r² by
x^(2/3). For the converse, the radius √(r²+t) bounds both r and √t,
so its cube controls both terms in the upper bound for x. The constants
in the gradient estimate are independent of r, t and x.
-/
namespace Cusp.SimpleWave

set_option maxHeartbeats 1200000 in
theorem cusp_scale {a b c d L B : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hd : 0 < d) (hL : 0 < L) (hB : 0 < B) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ r t x D : ℝ,
      0 ≤ r → 0 < t → 0 ≤ x → 0 ≤ D →
      a/3*r^3 + c*t*r ≤ x → x ≤ b/3*r^3 + d*t*r →
      L ≤ (b*r^2+d*t)*D → (a*r^2+c*t)*D ≤ B →
      m ≤ (t + x^((2:ℝ)/3))*D ∧ (t + x^((2:ℝ)/3))*D ≤ M := by
  let A := (a/3)^((2:ℝ)/3)
  let C := (b/3+d)^((2:ℝ)/3)
  let H := max (b/A) d
  have hA : 0 < A := Real.rpow_pos_of_pos (by positivity) _
  have hC : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  have hH : 0 < H := hd.trans_le (le_max_right _ _)
  have hmin := lt_min ha hc
  refine ⟨L/H,(C+1)*B/min a c,div_pos hL hH,div_pos (mul_pos (by positivity) hB) hmin,?_⟩
  intro r t x D hr ht hx hD lower upper h₁ h₂
  have cube (u : ℝ) (hu : 0 ≤ u) : (u^3)^((2:ℝ)/3) = u^2 := by
    rw [← Real.rpow_natCast_mul hu (3 : ℕ) ((2:ℝ)/3),
      show (↑(3 : ℕ) : ℝ) * (2/3) = 2 by norm_num,Real.rpow_two]
  have low : A*r^2 ≤ x^((2:ℝ)/3) := by
    have h : a/3*r^3 ≤ x := (le_add_of_nonneg_right (by positivity)).trans lower
    have h' := Real.rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [Real.mul_rpow (by positivity) (pow_nonneg hr 3),cube r hr] at h'
    exact h'
  let R := Real.sqrt (r^2+t)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have sq : R^2 = r^2+t := Real.sq_sqrt (by positivity)
  have hrR : r ≤ R := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right ht.le)
  have htR : t ≤ R^2 := by rw [sq]; exact le_add_of_nonneg_left (sq_nonneg _)
  have high : x^((2:ℝ)/3) ≤ C*(r^2+t) := by
    have h : x ≤ (b/3+d)*R^3 := by
      refine upper.trans ?_
      rw [add_mul,mul_assoc d t r]
      apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrR 3) (by positivity))
      exact mul_le_mul_of_nonneg_left
        ((mul_le_mul htR hrR hr (sq_nonneg R)).trans_eq (pow_succ R 2).symm) hd.le
    have h' := Real.rpow_le_rpow hx h (show (0:ℝ) ≤ 2/3 by norm_num)
    rw [Real.mul_rpow (by positivity) (pow_nonneg hR 3),cube R hR,sq] at h'
    exact h'
  constructor
  · have hbH : b ≤ H*A := (div_le_iff₀ hA).mp (le_max_left _ _)
    have h : b*r^2+d*t ≤ H*(t+x^((2:ℝ)/3)) := by
      rw [mul_add,add_comm (H*t)]
      refine add_le_add ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.le)
      calc
        b*r^2 ≤ H*A*r^2 := mul_le_mul_of_nonneg_right hbH (sq_nonneg _)
        _ = H*(A*r^2) := mul_assoc _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left low hH.le
    apply (div_le_iff₀ hH).mpr
    rw [mul_comm _ H,← mul_assoc]
    exact h₁.trans (mul_le_mul_of_nonneg_right h hD)
  · have h : t + x^((2:ℝ)/3) ≤ (C+1)*(r^2+t) := by
      rw [add_mul,one_mul,add_comm (C*_)]
      exact add_le_add (le_add_of_nonneg_left (sq_nonneg _)) high
    have h' : min a c*(r^2+t) ≤ a*r^2+c*t := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) ht.le)
    apply (le_div_iff₀ hmin).mpr
    calc
      _ ≤ (C+1)*(r^2+t)*D*min a c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hD) hmin.le
      _ = (C+1)*(min a c*(r^2+t)*D) := by ring
      _ ≤ (C+1)*B := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right h' hD).trans h₂) (by positivity)

end Cusp.SimpleWave
