import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
open scoped BigOperators

namespace DotMHD.WeightedMonomial

variable {ι : Type*} [DecidableEq ι] {S : Finset ι} {i j : ι}
  {g : ι → ℝ} {μ ε a b T B K : ℝ}

theorem keeping_one (hi : i ∈ S) (hg : ∀ l ∈ S, 0 ≤ g l) (hm : 0 ≤ μ)
    (hsmall : ∀ l ∈ S.erase i, g l ≤ B) (hpool : μ^b * g i ≤ T) :
    μ^b * (∏ l ∈ S, g l) ≤ T * B^(S.erase i).card := by
  have hprod : (∏ l ∈ S.erase i, g l) ≤ B^(S.erase i).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun l hl => hg l (Finset.mem_of_mem_erase hl)) hsmall
  rw [← Finset.mul_prod_erase S g hi, ← mul_assoc]
  exact mul_le_mul hpool hprod
    (Finset.prod_nonneg fun l hl => hg l (Finset.mem_of_mem_erase hl))
    ((mul_nonneg (Real.rpow_nonneg hm b) (hg i hi)).trans hpool)

theorem pay_short (hi : i ∈ S) (hj : j ∈ S.erase i) (hg : ∀ l ∈ S, 0 ≤ g l)
    (hm : 0 < μ) (hm₁ : μ ≤ 1) (he : 0 < ε)
    (hab : b ≤ a) (hpool : μ^b * g i ≤ T)
    (hshort : g j ≤ K*ε)
    (hlow : ∀ l ∈ (S.erase i).erase j, g l ≤ B) :
    ε⁻¹ * (μ^a * ∏ l ∈ S, g l) ≤ T * K * B^((S.erase i).erase j).card := by
  let R := (S.erase i).erase j
  have hprod : (∏ l ∈ R, g l) ≤ B^R.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun l hl => hg l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))) hlow
  have hprod₀ : 0 ≤ ∏ l ∈ R, g l :=
    Finset.prod_nonneg fun l hl => hg l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl))
  have hi₀ := hg i hi
  have hj₀ := hg j (Finset.mem_of_mem_erase hj)
  have hT := (mul_nonneg (Real.rpow_nonneg hm.le b) hi₀).trans hpool
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_left (hj₀.trans hshort) he
  have hp : μ^a * g i ≤ T :=
    (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hab) hi₀).trans hpool
  have hε : ε⁻¹ * g j ≤ K := by
    calc
      _ ≤ ε⁻¹ * (K * ε) := mul_le_mul_of_nonneg_left hshort (inv_nonneg.mpr he.le)
      _ = K := by rw [mul_comm K ε,← mul_assoc,inv_mul_cancel₀ he.ne',one_mul]
  rw [← Finset.mul_prod_erase S g hi, ← Finset.mul_prod_erase (S.erase i) g hj]
  calc
    _ = (μ^a * g i) * (ε⁻¹ * g j) * ∏ l ∈ R, g l := by unfold R; ring
    _ ≤ _ := mul_le_mul (mul_le_mul hp hε (mul_nonneg (inv_nonneg.mpr he.le) hj₀) hT)
      hprod hprod₀ (mul_nonneg hT hK)

end DotMHD.WeightedMonomial

#print axioms DotMHD.WeightedMonomial.keeping_one
#print axioms DotMHD.WeightedMonomial.pay_short

