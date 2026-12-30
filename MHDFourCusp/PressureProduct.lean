import MHDFourCusp.PressureChain

/-!
# Products of the blocks of a pressure derivative

Keep one factor in the energy whenever possible. If two blocks have
high order, there is room for two extra spatial derivatives on each
block and the weight supplies at least two spare powers of the minimum.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights Set
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Point} {α : Word}
  {q : Point → E} {f : E → F} {N : ℕ} {m B A r : ℝ}


variable {ι : Type} [DecidableEq ι] {S : Finset ι} {β : ι → Word}

omit [DecidableEq ι] in
theorem spare_margin (hh : 2 ≤ S.card)
    (hs : ∑ i ∈ S, (β i).length ≤ α.length+1)
    (ht : ∑ i ∈ S, (β i).count none ≤ α.count none+1)
    (hi : ∀ i ∈ S, 7 * sob 3 ≤ (β i).length) :
    (18:ℝ)/5 ≤ power α - ∑ i ∈ S, highLoss (β i) := by
  have hcard : (2:ℝ) ≤ S.card := by exact_mod_cast hh
  have hu : (∑ i ∈ S, highLoss (β i)) ≤
      ∑ i ∈ S, (Weights.degree (β i).length ((β i).count none) - 12) := by
    apply Finset.sum_le_sum
    intro i hmem
    have hlen : (14:ℝ) ≤ (β i).length := by
      have hlen' := hi i hmem
      norm_num [sob] at hlen'
      exact_mod_cast hlen'
    have hcount : (0:ℝ) ≤ (β i).count none := Nat.cast_nonneg _
    unfold highLoss loss
    have hfactor := high_factor (h := (2:ℝ)) (a := ((β i).length:ℝ))
      (t := ((β i).count none:ℝ)) (u := (2:ℝ))
      le_rfl (by linarith) hcount le_rfl
    norm_num [s₀, sob] at hfactor ⊢
    linarith only [hfactor]
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hu
  have htotal := degree_sum (n := (α.length:ℝ)) (p := (α.count none:ℝ)) S
    (fun i => ((β i).length:ℝ)) (fun i => ((β i).count none:ℝ))
    (by dsimp only; exact_mod_cast hs) (by dsimp only; exact_mod_cast ht)
  have hraw := b_ge_raw (s₀ 3) (α.length:ℝ) (α.count none:ℝ)
  unfold power
  norm_num [s₀, sob] at hraw ⊢
  linarith only [hu, htotal, hraw, hcard]

omit [DecidableEq ι] in
theorem spare (h : Sup N m B q x) (hm : 0 < m) (ho : m ≤ 1)
    (hh : 2 ≤ S.card) (hn : α.length ≤ N)
    (hs : ∑ i ∈ S, (β i).length ≤ α.length+1)
    (ht : ∑ i ∈ S, (β i).count none ≤ α.count none+1)
    (hi : ∀ i ∈ S, 7 * sob 3 ≤ (β i).length) :
    m ^ power α * ∏ i ∈ S, ‖jet (β i) q x‖ ≤ B ^ S.card * m^2 := by
  have hB := zero_le_one.trans h.one
  have hgap : 2 ≤ power α - ∑ i ∈ S, highLoss (β i) :=
    (show (2:ℝ) ≤ 18/5 by norm_num).trans (spare_margin hh hs ht hi)
  have hb := Cusp.Product.product_cost (F := 1) (C := fun _ => B)
    (fun i => highLoss (β i)) hh (fun _ _ => hB) hm ho zero_le_one le_rfl hgap
  simp only [mul_one,one_pow,Finset.prod_const] at hb
  refine le_trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod
    (fun _ _ => norm_nonneg _) ?_) (Real.rpow_pos_of_pos hm _).le) hb
  intro i h'
  have he : Selection.high S (fun i => (β i).length) 3 = S :=
    Finset.filter_true_of_mem hi
  have hr := Selection.room S (by decide : 2 ≤ 3)
    (hs.trans (Nat.add_le_add_right hn 1)) (by rw [he]; exact hh) i (by rw [he]; exact h')
  exact h.high _ (hi i h') hr

theorem product (h : Major N m B r A q x) (hn : α.length ≤ N)
    (hs : ∑ i ∈ S, (β i).length ≤ α.length)
    (ht : ∑ i ∈ S, (β i).count none ≤ α.count none)
    (hp : ∀ i ∈ S, 0 < (β i).length) (hne : S.Nonempty) :
    m ^ power α * r * ∏ i ∈ S, ‖jet (β i) q x‖ ≤ B ^ S.card * A := by
  let g := fun i => ‖jet (β i) q x‖
  have hg (i) : 0 ≤ g i := norm_nonneg _
  have hm := h.pos
  have hB := h.one
  have hr := h.weight
  have ha := h.base
  have he (i) (hi : i ∈ S) : (β i).length ≤ α.length :=
    (Finset.single_le_sum (f := fun j => (β j).length) (fun _ _ => Nat.zero_le _) hi).trans hs
  have small (U : Finset ι) (hu : U ⊆ S) (hl : ∀ i ∈ U, (β i).length < 7 * sob 3) :
      ∏ i ∈ U, g i ≤ B ^ U.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun i _ => hg i) fun i hi =>
      h.low _ (hp _ (hu hi)) (hl i hi) ((he _ (hu hi)).trans hn)
  let H := Selection.high S (fun i => (β i).length) 3
  rcases lt_or_ge H.card 2 with hh|hh
  · obtain ⟨i,hi,hlo⟩ := Selection.retain S hne hh
    have hq : (β i).count none ≤ α.count none :=
      (Finset.single_le_sum (f := fun j => (β j).count none) (fun _ _ => Nat.zero_le _) hi).trans ht
    have hw : m ^ power α ≤ m ^ power (β i) :=
      Real.rpow_le_rpow_of_exponent_ge hm h.small
        (b_mono _ (Nat.cast_le.mpr (he i hi)) (Nat.cast_le.mpr hq))
    have hl : m ^ power α * r * g i ≤ A :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hr) (hg i)).trans
        (h.field _ (hp i hi) ((he i hi).trans hn))
    have hc := small (S.erase i) (Finset.erase_subset _ _)
      (fun j hj => hlo j (Finset.mem_of_mem_erase hj) (Finset.mem_erase.mp hj).1)
    change _ * ∏ j ∈ S, g j ≤ _
    rw [← Finset.mul_prod_erase S g hi, ← mul_assoc,mul_comm _ A]
    exact mul_le_mul hl (hc.trans (pow_le_pow_right₀ hB
      (Finset.card_le_card (Finset.erase_subset _ _))))
      (Finset.prod_nonneg fun j _ => hg j) (zero_le_one.trans ha)
  · have hu : H ⊆ S := Finset.filter_subset _ _
    have hh' : ∀ i ∈ H, 7 * sob 3 ≤ (β i).length := fun _ hi => (Finset.mem_filter.mp hi).2
    have h₁ := small (S \ H) Finset.sdiff_subset (fun i hi =>
      lt_of_not_ge (fun ht => (Finset.mem_sdiff.mp hi).2
        (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hi).1,ht⟩)))
    have h₂ := spare (α := α) h.toSup hm h.small hh hn
      ((Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)).trans
        (hs.trans (Nat.le_succ _)))
      ((Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => Nat.zero_le _)).trans
        (ht.trans (Nat.le_succ _))) hh'
    have h₃ : m ^ power α * r * ∏ i ∈ H, g i ≤ B^H.card * A :=
      (mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (Real.rpow_pos_of_pos hm _).le h.unit)
        (Finset.prod_nonneg fun i _ => hg i)).trans
      (h₂.trans (mul_le_mul_of_nonneg_left
        ((pow_le_one₀ hm.le h.small).trans ha) (pow_nonneg (zero_le_one.trans hB) _)))
    change _ * ∏ j ∈ S, g j ≤ _
    rw [← Finset.prod_sdiff hu,mul_left_comm]
    have h₄ := mul_le_mul h₁ h₃
      (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos hm _).le hr)
        (Finset.prod_nonneg fun i _ => hg i))
      (pow_nonneg (zero_le_one.trans hB) _)
    rw [← mul_assoc _ _ A, ← pow_add,Finset.card_sdiff_add_card_eq_card hu] at h₄
    exact h₄

end MHDFourCusp.MHD.PressureWord.Products
end
