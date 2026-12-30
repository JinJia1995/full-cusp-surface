import FaadiBruno
import Mathlib.Tactic

open scoped BigOperators
namespace DotMHD.NormalAggregation
open Cusp.Commutator

theorem splits_length_bound {I : Type*} (k : ℕ) (w : List I) :
    (splits k w).length ≤ 2 ^ w.length := by
  induction w generalizing k with
  | nil => cases k <;> simp [splits]
  | cons i w ih =>
    simp only [splits,List.length_append,List.length_map,List.length_cons,pow_succ]
    have h₁ := ih (k-1)
    have h₂ := ih k
    omega

theorem list_norm_bound {I E : Type*} [NormedAddCommGroup E]
    (l : List I) (f : I → E) {C : ℝ} (h : ∀ i ∈ l, ‖f i‖ ≤ C) :
    ‖(l.map f).sum‖ ≤ (l.length : ℝ) * C := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (norm_add_le _ _).trans (by
      rw [add_comm _ C]
      exact add_le_add (h i (List.mem_cons_self ..)) (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem mul_list_sum {I : Type*} (l : List I) (f : I → ℝ) (m : ℝ) :
    m * (l.map f).sum = (l.map fun u => m * f u).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [mul_add,ih]

theorem term_budget {I : Type*} (α : List I) (N : ℕ)
    (hn : α.length ≤ N) (F : (List I × List I) → (List I × List I) → ℝ)
    {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (h : ∀ s ∈ splits 1 α, ∀ u ∈ splits 0 s.1, m * ‖F s u‖ ≤ A) :
    m * ‖((splits 1 α).map fun s => ((splits 0 s.1).map (F s)).sum).sum‖ ≤
      (2 : ℝ) ^ N * (2 ^ N * A) := by
  let g := fun s : List I × List I => ((splits 0 s.1).map (F s)).sum
  have hg : ∀ s ∈ splits 1 α, ‖m * g s‖ ≤ (2 : ℝ) ^ N * A := by
    intro s hs
    have hle : s.1.length ≤ N := (Nat.le.intro (order_of_split hs).2).trans hn
    have hL : ((splits 0 s.1).length : ℝ) ≤ (2 : ℝ)^N := by
      have hl := (splits_length_bound 0 s.1).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      exact_mod_cast hl
    have he : m * g s = ((splits 0 s.1).map fun u => m * F s u).sum :=
      mul_list_sum _ _ _
    rw [he]
    refine (list_norm_bound _ _ (fun u hu => ?_)).trans (mul_le_mul_of_nonneg_right hL hA)
    have hh := h s hs u hu
    simpa [Real.norm_eq_abs,abs_mul,abs_of_nonneg hm] using hh
  have he : m * ((splits 1 α).map g).sum = ((splits 1 α).map fun s => m * g s).sum :=
    mul_list_sum _ _ _
  have hL : ((splits 1 α).length : ℝ) ≤ (2 : ℝ)^N := by
    have hl := (splits_length_bound 1 α).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    exact_mod_cast hl
  change m * ‖((splits 1 α).map g).sum‖ ≤ _
  calc
    _ = ‖m * ((splits 1 α).map g).sum‖ := by rw [norm_mul, Real.norm_of_nonneg hm]
    _ = ‖((splits 1 α).map fun s => m * g s).sum‖ := by rw [he]
    _ ≤ _ := (list_norm_bound _ _ hg).trans (mul_le_mul_of_nonneg_right hL (by positivity))

private theorem smul_list_sum {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (l : List I) (f : I → E) (m : ℝ) :
    m • (l.map f).sum = (l.map fun u => m • f u).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [smul_add,ih]

theorem term_budget_state {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (α : List I) (N : ℕ)
    (hn : α.length ≤ N) (F : (List I × List I) → (List I × List I) → E)
    {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (h : ∀ s ∈ splits 1 α, ∀ u ∈ splits 0 s.1, m * ‖F s u‖ ≤ A) :
    m * ‖((splits 1 α).map fun s => ((splits 0 s.1).map (F s)).sum).sum‖ ≤
      (2 : ℝ) ^ N * (2 ^ N * A) := by
  let g := fun s : List I × List I => ((splits 0 s.1).map (F s)).sum
  have hg : ∀ s ∈ splits 1 α, ‖m • g s‖ ≤ (2 : ℝ) ^ N * A := by
    intro s hs
    have hle : s.1.length ≤ N := (Nat.le.intro (order_of_split hs).2).trans hn
    have hL : ((splits 0 s.1).length : ℝ) ≤ (2 : ℝ)^N := by
      have hl := (splits_length_bound 0 s.1).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
      exact_mod_cast hl
    have he : m • g s = ((splits 0 s.1).map fun u => m • F s u).sum :=
      smul_list_sum _ _ _
    rw [he]
    refine (list_norm_bound _ _ (fun u hu => ?_)).trans (mul_le_mul_of_nonneg_right hL hA)
    have hh := h s hs u hu
    simpa [norm_smul,Real.norm_eq_abs,abs_of_nonneg hm] using hh
  have he : m • ((splits 1 α).map g).sum = ((splits 1 α).map fun s => m • g s).sum :=
    smul_list_sum _ _ _
  have hL : ((splits 1 α).length : ℝ) ≤ (2 : ℝ)^N := by
    have hl := (splits_length_bound 1 α).trans (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
    exact_mod_cast hl
  change m * ‖((splits 1 α).map g).sum‖ ≤ _
  calc
    _ = ‖m • ((splits 1 α).map g).sum‖ := by rw [norm_smul, Real.norm_of_nonneg hm]
    _ = ‖((splits 1 α).map fun s => m • g s).sum‖ := by rw [he]
    _ ≤ _ := (list_norm_bound _ _ hg).trans (mul_le_mul_of_nonneg_right hL (by positivity))

end DotMHD.NormalAggregation
#print axioms DotMHD.NormalAggregation.splits_length_bound
#print axioms DotMHD.NormalAggregation.list_norm_bound
#print axioms DotMHD.NormalAggregation.term_budget


#print axioms DotMHD.NormalAggregation.term_budget_state
