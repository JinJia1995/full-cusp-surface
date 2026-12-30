import MHDFourCusp.RecoveryProductChain

/-!
# Estimates for the ordered sums in the pressure equations

For a short product each factor has order strictly below N. This saves
3/5 in the exponent. For the complete commutator a factor can have
order N and one extra time direction. The loss is at most 3/10.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Set Filter Topology
open Commutator (splits)
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {α β γ η : Word} {N k n : ℕ} {m T C D U S : ℝ} {x : Point}
  {Y : Point → E} {A : Point → Grad E →L[ℝ] F} {f : E → F}

structure Limit (α : Word) (n : ℕ) (S : ℝ) : Prop where
  each : ∀ β : Word, β.length ≤ n → β.count none ≤ α.count none + 1 → power β ≤ S
  total : degree α + 6/5 ≤ S + 21

theorem short (h : 1 ≤ power α) : Limit α (α.length - 1) (power α - 3/5) where
  each β hβ ht := by
    have hn : 0 < α.length := by
      by_contra! h'
      have he : α = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h')
      subst α
      norm_num [power_eq,degree,Weights.degree] at h
    exact short_le h (by omega) ht
  total := by linarith only [degree_weight α]

theorem full (α : Word) : Limit α α.length (power α + 3/10) where
  each _ hβ ht := long_le hβ ht
  total := by linarith only [degree_weight α]

theorem grad_max (hY : ContDiffAt ℝ ∞ Y x) (γ : Word) :
    ∃ i : Index, ‖jet γ (gradient Y) x‖ ≤ ‖jet (i :: γ) Y x‖ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun i : Index => ‖jet (i :: γ) Y x‖) Finset.univ_nonempty
  refine ⟨i,(pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => ?_⟩
  rw [jet_gradient hY, ← jet_cons]
  exact hi j (Finset.mem_univ _)

theorem gradient_product (hm : 0 < m) (hm' : m ≤ 1)
    (hY : ContDiffAt ℝ ∞ Y x) (hy : Tame N m T U Y x) (ha : Tame N m T C A x)
    (hα : α.length ≤ N) (hη : η.length ≤ α.length) (ht : η.count none ≤ α.count none)
    (hs : Limit α n S) (hp : (β,γ) ∈ splits k η) (hβ : β.length ≤ n)
    (hγ : γ.length + 1 ≤ n) (hn : n ≤ N) :
    m ^ S * ‖jet β A x (jet γ (gradient Y) x)‖ ≤ C*U*T := by
  obtain ⟨i,hi⟩ := grad_max hY γ
  have hl := (Commutator.order_of_split hp).2
  have he := split_time hp
  have hh := (jet β A x).le_opNorm (jet γ (gradient Y) x)
  have hb := hh.trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  refine (mul_le_mul_of_nonneg_left hb (Real.rpow_pos_of_pos hm S).le).trans ?_
  apply split_bound hm hm' (norm_nonneg _) (norm_nonneg _) (ha β (by omega))
    (hy (i :: γ) (by rw [List.length_cons];omega))
  · rw [List.length_cons];omega
  · rw [List.length_cons];omega
  · exact hs.each _ hβ (by omega)
  · apply hs.each (i :: γ) hγ
    rw [List.count_cons]
    split <;> omega
  · have hd : degree η ≤ degree α := by
      have ht' : (η.count none:ℝ) ≤ α.count none := by exact_mod_cast ht
      have hη' : (η.length:ℝ) ≤ α.length := by exact_mod_cast hη
      unfold degree Weights.degree
      linarith only [ht',hη']
    rw [cons_degree,← add_assoc,split_degree hp]
    split <;> linarith only [hd,hs.total]

theorem nonlinear_bound (hm : 0 < m) (hm' : m ≤ 1) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hC : 0 ≤ C) (hy : Tame N m T U Y x)
    (hf : Tame N m T C (fderiv ℝ f ∘ Y) x) (hα : α.length ≤ N) (h : 1 ≤ power α) :
    m ^ (power α - 3/5) * ‖nonlinear α f Y x‖ ≤ (2:ℝ)^N * (C*U) * T := by
  have hh := mul_nonneg (mul_nonneg hC hU) hT
  cases α with
  | nil =>
    rw [nonlinear,norm_zero,mul_zero,mul_assoc]
    exact mul_nonneg (by positivity) hh
  | cons i α =>
    simp only [List.length_cons] at hα
    rw [nonlinear,terms,mul_assoc ((2:ℝ)^N)]
    refine sum_splits (Nat.le_of_succ_le hα) _ hm hh ?_
    intro β γ hp
    obtain ⟨_,hβ,hγ⟩ := nonlinear_order hp
    have ht := split_time hp
    have hl := (Commutator.order_of_split hp).2
    simp only [← jet_cons (f := Y)]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
      (Real.rpow_pos_of_pos hm _).le).trans ?_
    apply split_bound hm hm' (norm_nonneg _) (norm_nonneg _) (hf β (by omega))
      (hy (i :: γ) (by rw [List.length_cons];omega))
    · rw [List.length_cons];omega
    · rw [List.length_cons];omega
    · apply short_le h
      · rw [List.length_cons];omega
      · rw [List.count_cons];split <;> omega
    · apply short_le h
      · rw [List.length_cons,List.length_cons];omega
      · rw [List.count_cons,List.count_cons];split <;> omega
    · rw [cons_degree i γ,← add_assoc,split_degree hp,← cons_degree]
      linarith only [(short h).total]

theorem interior_bound (hm : 0 < m) (hm' : m ≤ 1) (hT : 0 ≤ T)
    (hU : 0 ≤ U) (hC : 0 ≤ C) (hY : ContDiffAt ℝ ∞ Y x)
    (hy : Tame N m T U Y x) (ha : Tame N m T C A x)
    (hα : α.length ≤ N) (h : 1 ≤ power α) :
    m ^ (power α - 3/5) * ‖interior 2 α A (gradient Y) x‖ ≤ (2:ℝ)^N * (C*U) * T := by
  have hh := mul_nonneg (mul_nonneg hC hU) hT
  rw [interior,mul_assoc ((2:ℝ)^N)]
  refine sum_splits hα _ hm hh ?_
  intro β γ hp
  simp only
  split
  · simpa using hh
  · rename_i hγ
    obtain ⟨_,hb,hg⟩ := interior_order hp hγ
    exact gradient_product hm hm' hY hy ha hα le_rfl le_rfl (short h) hp
      (by omega) (by omega) (by omega)

theorem error_bound {P : E → Grad E →L[ℝ] F}
    (hm : 0 < m) (hm' : m ≤ 1) (hT : 0 ≤ T) (hU : 0 ≤ U) (hC : 0 ≤ C)
    (hY : ContDiffAt ℝ ∞ Y x) (hy : Tame N m T U Y x)
    (ha : Tame N m T C (P ∘ Y) x) (hf : Tame N m T D (f ∘ Y) x)
    (hα : α.length ≤ N) (hη : η.length ≤ α.length) (ht : η.count none ≤ α.count none)
    (hn : 0 < η.length) (hs : Limit α η.length S) :
    m ^ S * ‖error η P f Y x‖ ≤ (D + (2:ℝ)^N * (C*U)) * T := by
  rw [error,add_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.rpow_pos_of_pos hm S).le).trans ?_
  rw [mul_add]
  refine add_le_add (weaken hm hm' (hs.each η le_rfl (by omega)) (norm_nonneg _)
    ((hf η (by omega)).high hn)) ?_
  rw [terms,mul_assoc ((2:ℝ)^N)]
  refine sum_splits (hη.trans hα) _ hm (mul_nonneg (mul_nonneg hC hU) hT) ?_
  intro β γ hp
  obtain ⟨_,hb,hg⟩ := nonlinear_order hp
  exact gradient_product hm hm' hY hy ha hα hη ht hs hp hb hg (hη.trans hα)

end MHDFourCusp.MHD.PressureWord.Recovery.Product
end
