import PairDensity

/-!
# The exponents in the integral of the top order pairings

The four moments correspond to the energy, the two row estimates
and the transverse exchange. A word with no time derivative uses
no bound on the fourth moment.
-/
namespace Cusp.TopTest
open MeasureTheory
noncomputable section
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a μ D H M : ℝ} {p : ℕ}

def pairCost (ι : Type*) (D M H : ℝ) (p : ℕ) (K B C Y : ℝ) :=
  2*K + Jet.fineCost ι M H * B + Jet.roughCost ι M H * C +
    (p:ℝ)*D*(K + H*M*Y)

omit [Fintype ι] in
theorem pairCost_nonneg {K B C Y : ℝ} (ι : Type*) (p : ℕ)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hY : 0 ≤ Y) :
    0 ≤ pairCost ι D M H p K B C Y := by
  have hf := Jet.fineCost_nonneg ι M H
  have hr := Jet.roughCost_nonneg ι M H
  unfold pairCost
  positivity

theorem scaled_pair {s w K F a b : ℝ} (hm : 0 < μ)
    (hs : w*s ≤ K * μ^b * F^2) :
    w * (μ^a * s) ≤ K * μ^(a+b) * F^2 := by
  rw [Real.rpow_add hm]
  exact (show w * (μ^a * s) = μ^a * (w*s) by ring).trans_le
    ((mul_le_mul_of_nonneg_left hs (Real.rpow_pos_of_pos hm a).le).trans_eq (by ring))

theorem counted_cost {s y w K F Y : ℝ}
    (hm : 0 < μ) (hD : 0 ≤ D) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hs : w*s ≤ K*F^2) (hy : 0 < p → w*y ≤ Y * μ^((3:ℝ)/5) * F^2) :
    w * ((p:ℝ)*D*(μ^(-(7:ℝ)/10)*s + H*M*μ^(-(13:ℝ)/10)*y)) ≤
      (p:ℝ)*D*(K+H*M*Y) * (μ^(-(7:ℝ)/10)*F^2) := by
  by_cases hp : 0 < p
  · have hu := scaled_pair (a := -(13:ℝ)/10) hm (hy hp)
    rw [show -(13:ℝ)/10 + 3/5 = -7/10 by norm_num] at hu
    have hv := add_le_add (mul_le_mul_of_nonneg_left hs
      (Real.rpow_pos_of_pos hm (-(7:ℝ)/10)).le) (mul_le_mul_of_nonneg_left hu (mul_nonneg hH hM))
    have h := mul_le_mul_of_nonneg_left hv (mul_nonneg (Nat.cast_nonneg (α := ℝ) p) hD)
    linarith only [h]
  · simp [Nat.eq_zero_of_not_pos hp]

omit [Fintype ι] in
theorem major_cost (ι : Type*) {s f g y w K B C F Y : ℝ}
    (hm : 0 < μ) (h1 : μ ≤ 1) (hD : 0 ≤ D) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hK : 0 ≤ K) (hY : 0 ≤ Y)
    (hs : w*s ≤ K*F^2) (hf : w*f ≤ B * μ^(-(3:ℝ)/5) * F^2)
    (hg : w*g ≤ C * μ^(-(8:ℝ)/5) * F^2)
    (hy : 0 < p → w*y ≤ Y * μ^((3:ℝ)/5) * F^2) :
    w * major ι μ D M H p s f g y ≤ pairCost ι D M H p K B C Y * (μ^(-(4:ℝ)/5)*F^2) := by
  have hf' := scaled_pair (a := -(1:ℝ)/5) hm hf
  have hg' := scaled_pair (a := (4:ℝ)/5) hm hg
  rw [show -(1:ℝ)/5 + -3/5 = -4/5 by norm_num] at hf'
  rw [show (4:ℝ)/5 + -8/5 = -4/5 by norm_num] at hg'
  have hy' := counted_cost hm hD hM hH hs hy
  have he := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge hm h1 (show -(4:ℝ)/5 ≤ -7/10 by norm_num))
    (sq_nonneg F)) (show 0 ≤ (p:ℝ)*D*(K+H*M*Y) by positivity)
  have ht := add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*μ^(-(4:ℝ)/5) by positivity))
    (mul_le_mul_of_nonneg_left hf' (Jet.fineCost_nonneg ι M H)))
    (mul_le_mul_of_nonneg_left hg' (Jet.roughCost_nonneg ι M H))) (hy'.trans he)
  unfold major pairCost
  linarith only [ht]

end
end Cusp.TopTest
