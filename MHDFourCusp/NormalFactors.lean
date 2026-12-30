import FaadiBruno
import Mathlib.Tactic
open scoped BigOperators

namespace DotMHD.NormalAggregation
open Cusp.Chain Cusp.Commutator

variable {I : Type*} {δ : List I}

def factors (δ η ν : List I) (c : OrderedFinpartition δ.length) :
    Fin 2 ⊕ Fin c.length → List I
  | .inl i => if i = 0 then η else ν
  | .inr i => block δ c i

theorem sum_factors {M : Type*} [AddCommMonoid M] {η ν : List I}
    (c : OrderedFinpartition δ.length) (f : List I → M) :
    (∑ i, f (factors δ η ν c i)) = f η + f ν + ∑ i, f (block δ c i) := by
  rw [Fintype.sum_sum_type, Fin.sum_univ_two]
  simp [factors]

theorem prod_factors {M : Type*} [CommMonoid M] {η ν : List I}
    (c : OrderedFinpartition δ.length) (f : List I → M) :
    (∏ i, f (factors δ η ν c i)) = f η * f ν * ∏ i, f (block δ c i) := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp [factors]

theorem prod_slots {M : Type*} [CommMonoid M] {n : ℕ}
    (h v : M) (f : Fin n → M) :
    (∏ i : Fin 2 ⊕ Fin n, Sum.elim (fun j => if j = 0 then h else v) f i) =
      h * v * ∏ i, f i := by
  rw [Fintype.prod_sum_type, Fin.prod_univ_two]
  simp

theorem slots_word_budget [DecidableEq I] {α β γ η : List I}
    {normal time : I} (hnt : normal ≠ time)
    (hOuter : (β,γ) ∈ splits 1 α) (hInner : (δ,η) ∈ splits 0 β)
    (c : OrderedFinpartition δ.length) :
    (∑ i, (factors δ η (normal :: γ) c i).length) = α.length + 1 ∧
    (∑ i, (factors δ η (normal :: γ) c i).count time) = α.count time := by
  obtain ⟨hβ,hOut⟩ := order_of_split hOuter
  have hIn := (order_of_split hInner).2
  have hCtOut := count_of_split hOuter time
  have hCtIn := count_of_split hInner time
  have hn : (normal :: γ).count time = γ.count time := by
    simp [List.count_cons, hnt, Ne.symm hnt]
  rw [sum_factors, sum_factors, sum_length, sum_count, hn]
  simp only [List.length_cons]
  omega

end DotMHD.NormalAggregation
#print axioms DotMHD.NormalAggregation.slots_word_budget
#print axioms DotMHD.NormalAggregation.prod_factors

#print axioms DotMHD.NormalAggregation.prod_slots
