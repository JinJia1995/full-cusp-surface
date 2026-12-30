import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

set_option autoImplicit false
noncomputable section

namespace DotMHD
def degree (n t : ℝ) := 9/10*n + 3/10*t
def power (n t : ℝ) := max 0 (degree n t - 96/5)
def relaxed (n t : ℝ) := power (n+2) t + 3/5

theorem retained_high_exponent {n t : ℝ} (hn : 14 ≤ n) (ht : 0 ≤ t) :
    max (power n t) (relaxed n t) ≤ degree n t - 12 := by
  unfold relaxed power degree
  refine max_le (max_le ?_ ?_) ?_
  · linarith
  · linarith
  · apply (le_sub_iff_add_le).mp ?_
    refine max_le ?_ ?_ <;> linarith

theorem retained_gap {ι : Type*} (S : Finset ι) (n t e : ι → ℝ)
    {N T : ℝ} (hs : (2 : ℝ) ≤ S.card)
    (hn : (∑ j ∈ S, n j) ≤ N+1) (ht : (∑ j ∈ S, t j) ≤ T+1)
    (he : ∀ j ∈ S, e j ≤ degree (n j) (t j)-12) :
    (18 : ℝ)/5 ≤ power N T - ∑ j ∈ S, e j := by
  have hb := Finset.sum_le_sum he
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hb
  have hc : (∑ j ∈ S, degree (n j) (t j)) ≤ degree N T + 6/5 := by
    unfold degree
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hp : degree N T - 96/5 ≤ power N T := le_max_right _ _
  linarith

theorem retain_one {ι : Type*} [DecidableEq ι] (S : Finset ι) (v e : ι → ℝ)
    {i : ι} {m p B T : ℝ} (hi : i ∈ S) (hm : 0 < m) (hu : m ≤ 1)
    (hB : 0 ≤ B) (hT : 0 ≤ T) (hv : ∀ j ∈ S, 0 ≤ v j)
    (hret : m ^ e i * v i ≤ T)
    (hother : ∀ j ∈ S.erase i, v j ≤ B * m ^ (-e j))
    (hgap : 2 ≤ p - ∑ j ∈ S, e j) :
    m ^ p * (∏ j ∈ S, v j) ≤ T * B ^ (S.erase i).card * m ^ 2 := by
  have hret' : v i ≤ T * m ^ (-e i) := by
    have h := mul_le_mul_of_nonneg_right hret (Real.rpow_pos_of_pos hm (-e i)).le
    rwa [mul_right_comm (m ^ e i), ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero,
      one_mul] at h
  let c : ι → ℝ := fun j => if j = i then T else B
  have hc (j : ι) : 0 ≤ c j := by dsimp [c]; split <;> assumption
  have hterm (j : ι) (hj : j ∈ S) : v j ≤ c j * m ^ (-e j) := by
    by_cases hji : j = i
    · subst j
      simpa [c] using hret'
    · simpa [c, hji] using hother j (Finset.mem_erase.mpr ⟨hji,hj⟩)
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_prod hv hterm)
    (Real.rpow_pos_of_pos hm p).le).trans ?_
  have hprod : (∏ j ∈ S, c j) = T * B ^ (S.erase i).card := by
    rw [← Finset.mul_prod_erase S c hi]
    congr 1
    · simp [c]
    · rw [← Finset.prod_const]
      exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_erase.mp hj).1
  rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hm, Finset.sum_neg_distrib,
    mul_left_comm, ← Real.rpow_add hm, ← sub_eq_add_neg, hprod]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hT (pow_nonneg hB _))
  rw [← Real.rpow_two]
  exact Real.rpow_le_rpow_of_exponent_ge hm hu hgap

theorem cancel_inverse {m ε A T : ℝ} (hm : 0 < m) (hu : m ≤ 1) (he : 0 < ε)
    (hT : 0 ≤ T)
    (h : m ^ ((1:ℝ)/10) ≤ A * ε) :
    ε⁻¹ * (m^2 * T) ≤ A * T := by
  have h' : m^2 ≤ m ^ ((1:ℝ)/10) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hm hu (by norm_num)
  calc
    _ ≤ ε⁻¹ * ((A * ε) * T) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h'.trans h) hT)
        (inv_nonneg.mpr he.le)
    _ = _ := by field_simp <;> ring

#print axioms retained_high_exponent
#print axioms retained_gap
#print axioms retain_one
#print axioms cancel_inverse
end DotMHD