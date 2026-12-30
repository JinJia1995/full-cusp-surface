import MHDFourCusp.PressureProduct

/-!
# Finite order bounds for a local nonlinear map

The constant is chosen before the time and the point. It involves the
range of the state and finitely many derivatives of the map on that range.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights Set
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Point} {α : Word}
  {q : Point → E} {f : E → F} {N : ℕ} {m B A r : ℝ}


variable {K : Set E} {D : ℝ}

structure Derivatives (K : Set E) (N : ℕ) (D : ℝ) (f : E → F) : Prop where
  pos : 0 ≤ D
  smooth : ∀ z ∈ K, ContDiffAt ℝ ∞ f z
  bound : ∀ z ∈ K, ∀ i ≤ N, ‖iteratedFDeriv ℝ i f z‖ ≤ D

theorem finite_cost (hk : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ ∞ f z) (N : ℕ) :
    ∃ D, Derivatives K N D f := by
  let P (z : E) := ∑ i ∈ Finset.range (N+1), ‖iteratedFDeriv ℝ i f z‖
  have hp : ContinuousOn P K := by
    refine continuousOn_finset_sum _ fun i _ z hz => ?_
    exact ((hf z hz).iteratedFDeriv_right (i := i) (m := 0)
      (by rw [zero_add]; exact WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))).continuousAt.norm.continuousWithinAt
  obtain ⟨D,hd⟩ := hk.exists_bound_of_continuousOn hp
  refine ⟨max D 0,le_max_right _ _,hf,fun z hz i hi => ?_⟩
  have hl : ‖iteratedFDeriv ℝ i f z‖ ≤ P z :=
    Finset.single_le_sum (f := fun j => ‖iteratedFDeriv ℝ j f z‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact hl.trans ((le_abs_self _).trans ((hd z hz).trans (le_max_left _ _)))

def cost (N : ℕ) (D B : ℝ) :=
  (∑ i ∈ Finset.range (N+1), (Fintype.card (OrderedFinpartition i) : ℝ)) * (D * B^N)

private theorem count_block (α : Word) (c : OrderedFinpartition α.length) :
    ∑ i, (block α c i).count none = α.count none := by
  have e : ∀ l : Word, @List.count Index instBEqOfDecidableEq none l = l.count none := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.count_cons,beq_iff_eq] at ih ⊢
      rw [ih]
  simpa only [e] using sum_count α c none

theorem composition (h : Major N m B r A q x) (hq : ContDiffAt ℝ ∞ q x)
    (hd : Derivatives K N D f) (hk : q x ∈ K)
    (ha : 0 < α.length) (hn : α.length ≤ N) :
    m ^ power α * r * ‖jet α (f ∘ q) x‖ ≤ cost N D B * A := by
  have hD := hd.pos
  have hB := zero_le_one.trans h.one
  have hA := zero_le_one.trans h.base
  have hw := mul_nonneg (Real.rpow_pos_of_pos h.pos (power α)).le h.weight
  rw [partition α hq (hd.smooth _ hk)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _c : OrderedFinpartition α.length, D * (B^N * A)) ?_ ?_
  · refine Finset.sum_le_sum fun c _ => ?_
    have hp := product (S := Finset.univ) (β := block α c) h hn
      (sum_length α c).le (count_block α c).le (fun i _ => block_pos α c i)
      ⟨⟨0,c.length_pos ha⟩, Finset.mem_univ _⟩
    rw [Finset.card_univ,Fintype.card_fin] at hp
    have hl := c.length_le.trans hn
    refine (mul_le_mul_of_nonneg_left (ContinuousMultilinearMap.le_opNorm _ _) hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul (hd.bound _ hk _ hl)
      (hp.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hl) hA))
      (mul_nonneg hw (Finset.prod_nonneg fun _ _ => norm_nonneg _)) hD
  · rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cost,mul_assoc _ _ A,mul_assoc D]
    exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
      (f := fun i => (Fintype.card (OrderedFinpartition i) : ℝ))
      (fun _ _ => Nat.cast_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (by positivity)

end MHDFourCusp.MHD.PressureWord.Products
end
