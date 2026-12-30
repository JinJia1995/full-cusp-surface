import MHDFourCusp.FieldReflectedPulse

/-!
# Counting each unordered interaction exactly once on reflection
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Parity (reverseState)
open EqualRates (exchange exchange_c exchange_genuine exchange_column)

open PlaneEquations (pair)
open MeasureTheory

def flip : Family ≃ Family :=
  ⟨exchange,exchange,EqualRates.exchange_twice,EqualRates.exchange_twice⟩

theorem exchange_sum (f : Family → ℝ) :
    (∑ i, f i) = ∑ i, f (exchange i) := (flip.sum_comp f).symm

theorem exchange_others (f : Family → ℝ) (i : Family) :
    (∑ j ∈ Finset.univ.erase (exchange i), f j) =
    ∑ j ∈ Finset.univ.erase i, f (exchange j) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),
    Finset.sum_erase_eq_sub (Finset.mem_univ _),exchange_sum f]

private def term (b : ℝ) (V : ℝ → ℝ) (i : Family) (a : ℝ) (j k : Family) :=
  pair i (background b) j k * ∫ t in Ioi (0:ℝ), overlap b (pulse V) i j k a t

private theorem term_flip (b : ℝ) (V : ℝ → ℝ) (i : Family) (a : ℝ) (j k : Family) :
    term b V i a k j = term b V i a j k := by
  have e : overlap b (pulse V) i k j a = overlap b (pulse V) i j k a :=
    funext fun _ => mul_comm _ _
  rw [term,term,PlaneEquations.pair_apply,PlaneEquations.pair_apply,e]
  ring

private theorem twice (b : ℝ) (V : ℝ → ℝ) (i : Family) (a : ℝ) :
    2 * (∑ j, ∑ k with j < k, term b V i a j k) = ∑ j, ∑ k, term b V i a j k := by
  have hd : ∀ j, term b V i a j j = 0 := by
    intro j
    rw [term,PlaneEquations.pair_apply,sub_self,zero_mul,zero_mul]
  rw [Interaction.sum_pairs _ hd,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [term_flip b V i a j k,two_mul]

theorem Shape.reverse_V₂ {V : ℝ → ℝ} {b q : ℝ} (h : Shape V q) (hb : b ∈ fields)
    (i : Family) (a : ℝ) :
    V₂ b (pulse V) (exchange i) (-a) = -V₂ b (pulse V) i a := by
  have eq : (∑ j, ∑ k, term b V (exchange i) (-a) j k) =
      -(∑ j, ∑ k, term b V i a j k) := by
    rw [exchange_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [exchange_sum,← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [term,term,pair_reverse hb,h.reverse_overlap,neg_mul]
  rw [← twice,← twice] at eq
  have cancel := (mul_right_injective₀ (by norm_num : (2:ℝ) ≠ 0))
  rw [← mul_neg] at eq
  rw [V₂,V₂,h.reverse_initial hb,neg_add]
  exact congrArg (_ + ·) (cancel eq)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.exchange_sum
#print axioms MHDFourCusp.MHD.General.SingleBump.exchange_others
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reverse_V₂
