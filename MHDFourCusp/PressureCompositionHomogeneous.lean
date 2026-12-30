import MHDFourCusp.PressureComposition
import MHDFourCusp.RecoveryProductChain

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights Set
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {x : Point} {α : Word}
  {q : Point → E} {f : E → F} {N : ℕ} {m B A r : ℝ}

/-- The largest factor stays in the weak energy even when several factors
require Sobolev weights. Two long factors leave enough degree for this. -/
theorem homogeneous_product_gain {ι : Type} [DecidableEq ι] {S : Finset ι} {β : ι → Word}
    (h : Sup N m B q x) (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hE : ∀ word : Word, 0 < word.length → word.length ≤ N → m ^ power word * r * ‖jet word q x‖ ≤ A)
    (hn : α.length ≤ N) (hs : ∑ j ∈ S, (β j).length ≤ α.length)
    (ht : ∑ j ∈ S, (β j).count none ≤ α.count none)
    (hp : ∀ j ∈ S, 0 < (β j).length) (hne : S.Nonempty)
    (G : ℝ) (hG : G ≤ 9/10) (hpG : G ≤ power α)
    (hparts : G = 0 ∨ 2 ≤ S.card) :
    m ^ (power α - G) * r * ∏ j ∈ S, ‖jet (β j) q x‖ ≤ B ^ S.card * A := by
  obtain ⟨i,hi,hiMax⟩ := Finset.exists_max_image S (fun j => (β j).length) hne
  let V := S.erase i
  let d := Recovery.Product.degree
  let g := fun j => ‖jet (β j) q x‖
  let e := fun j => if 7 * sob 3 ≤ (β j).length then highLoss (β j) else 0
  have hB : 0 ≤ B := zero_le_one.trans h.one
  have hdeg : ∑ j ∈ S, d (β j) ≤ d α := by
    have hL : ∑ j ∈ S, ((β j).length:ℝ) ≤ α.length := by exact_mod_cast hs
    have hT : ∑ j ∈ S, ((β j).count none:ℝ) ≤ α.count none := by exact_mod_cast ht
    simp only [d, Recovery.Product.degree, Weights.degree, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith only [hL,hT]
  have hlen (j : ι) (hj : j ∈ S) : (β j).length ≤ N :=
    (Finset.single_le_sum (f := fun k => (β k).length) (fun _ _ => Nat.zero_le _) hj).trans (hs.trans hn)
  have hhigh (j : ι) (hj : 7 * sob 3 ≤ (β j).length) : e j ≤ d (β j)-12 := by
    have hj' : (14:ℝ) ≤ (β j).length := by norm_num [sob] at hj; exact_mod_cast hj
    have hp' := high_factor (h := (2:ℝ)) (a := ((β j).length:ℝ))
      (t := ((β j).count none:ℝ)) (u := (2:ℝ))
      le_rfl (by linarith) (Nat.cast_nonneg _) le_rfl
    simp only [e,if_pos hj,highLoss,loss, d, Recovery.Product.degree]
    norm_num [s₀, sob] at hp' ⊢
    linarith only [hp']
  have hbound (j : ι) (hj : j ∈ V) : m ^ e j * g j ≤ B := by
    have hjS := Finset.mem_of_mem_erase hj
    by_cases hjH : 7 * sob 3 ≤ (β j).length
    · have hHi : 7 * sob 3 ≤ (β i).length := hjH.trans (hiMax j hjS)
      have hH : 2 ≤ (Selection.high S (fun k => (β k).length) 3).card := by
        have hi' : i ∈ Selection.high S (fun k => (β k).length) 3 :=
          Finset.mem_filter.mpr ⟨hi,hHi⟩
        have hj' : j ∈ Selection.high S (fun k => (β k).length) 3 :=
          Finset.mem_filter.mpr ⟨hjS,hjH⟩
        have hs' : ({i,j} : Finset ι) ⊆ Selection.high S (fun k => (β k).length) 3 := by
          intro k hk
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl
          · exact hi'
          · exact hj'
        have hc := Finset.card_le_card hs'
        rwa [Finset.card_pair (Ne.symm (Finset.mem_erase.mp hj).1)] at hc
      have hroom := Selection.room S (by decide : 2 ≤ 3)
        (hs.trans (hn.trans (Nat.le_succ _))) hH j (Finset.mem_filter.mpr ⟨hjS,hjH⟩)
      change m ^ e j * ‖jet (β j) q x‖ ≤ B
      rw [show e j = highLoss (β j) from if_pos hjH]
      refine (mul_le_mul_of_nonneg_left (h.high _ hjH hroom) (Real.rpow_nonneg hm.le _)).trans_eq ?_
      rw [mul_left_comm, ← Real.rpow_add hm, add_neg_cancel, Real.rpow_zero, mul_one]
    · change m ^ e j * ‖jet (β j) q x‖ ≤ B
      simpa only [e,if_neg hjH, Real.rpow_zero, one_mul] using
        (h.low _ (hp _ hjS) (lt_of_not_ge hjH) (hlen _ hjS))
  have hpEq (word : Word) : power word = Recovery.Product.power word := by
    rw [power, Recovery.Product.power, StripNorm.lowPower, Top.count_eq] <;> rfl
  have hgap : power (β i) + ∑ j ∈ V, e j ≤ power α - G := by
    by_cases H : ∃ j ∈ V, 7 * sob 3 ≤ (β j).length
    · obtain ⟨j,hj,hjH⟩ := H
      have hHi := hjH.trans (hiMax j (Finset.mem_of_mem_erase hj))
      have hi14 : (14:ℝ) ≤ (β i).length := by norm_num [sob] at hHi; exact_mod_cast hHi
      have hi12 : 12 ≤ d (β i) := by linarith only [hi14, Recovery.Product.degree_lo (β i)]
      have hip : power (β i) ≤ d (β i)-12 := by
        rw [hpEq, Recovery.Product.power_eq]
        exact max_le (by linarith) (by dsimp [d]; linarith)
      have he (k : ι) (hk : k ∈ V.erase j) : e k ≤ d (β k) := by
        by_cases hh : 7 * sob 3 ≤ (β k).length
        · exact (hhigh k hh).trans (by linarith)
        · simpa only [e,if_neg hh] using Recovery.Product.degree_pos (β k)
      have hsum := Finset.sum_le_sum he
      have hdV := Finset.add_sum_erase V (fun k => d (β k)) hj
      have heV := Finset.add_sum_erase V e hj
      have hdS := Finset.add_sum_erase S (fun k => d (β k)) hi
      change d (β i) + (∑ k ∈ V, d (β k)) = _ at hdS
      have hdα : d α ≤ power α + 96/5 := by rw [hpEq]; exact Recovery.Product.degree_weight α
      linarith only [hdeg,hhigh j hjH,hip,hsum,hdV,heV,hdS,hdα,hG]
    · have he : ∑ j ∈ V, e j = 0 := Finset.sum_eq_zero fun j hj =>
        if_neg (fun hh => H ⟨j,hj,hh⟩)
      have hd := (Finset.single_le_sum (f := fun j => d (β j))
        (fun _ _ => Recovery.Product.degree_pos _) hi).trans hdeg
      rw [he,add_zero]
      rcases hparts with hzero|hpair
      · rw [hzero, sub_zero, hpEq, hpEq]
        exact Recovery.Product.power_mono hd
      · obtain ⟨j,hj,hji⟩ := Finset.exists_ne_of_one_lt_card hpair i
        have hjV : j ∈ V := Finset.mem_erase.mpr ⟨hji,hj⟩
        have h₂ : d (β j) ≤ ∑ k ∈ V, d (β k) :=
          Finset.single_le_sum (f := fun k => d (β k))
            (fun _ _ => Recovery.Product.degree_pos _) hjV
        have hj0 : (1:ℝ) ≤ (β j).length := by exact_mod_cast hp j hj
        have hj9 : (9/10:ℝ) ≤ d (β j) := by
          linarith only [hj0,Recovery.Product.degree_lo (β j)]
        have hdS := Finset.add_sum_erase S (fun k => d (β k)) hi
        change d (β i) + (∑ k ∈ V, d (β k)) = _ at hdS
        have hdα : d α ≤ power α + 96/5 := by rw [hpEq]; exact Recovery.Product.degree_weight α
        rw [hpEq (β i),Recovery.Product.power_eq]
        exact max_le (sub_nonneg.mpr hpG) (by linarith only [h₂,hj9,hdS,hdα,hdeg,hG])
  have hprod : (∏ j ∈ V, m ^ e j * g j) ≤ B ^ V.card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod
      (fun _ _ => mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _)) hbound
  have htop := hE (β i) (hp i hi) (hlen i hi)
  calc
    _ ≤ m ^ (power (β i) + ∑ j ∈ V, e j) * r * ∏ j ∈ S, g j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hgap) hr)
        (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = (m ^ power (β i) * r * g i) * ∏ j ∈ V, m ^ e j * g j := by
      rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hm, Real.rpow_add hm,
        ← Finset.mul_prod_erase S g hi]
      ring
    _ ≤ A * B ^ V.card := mul_le_mul htop hprod
      (Finset.prod_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg hm.le _) (norm_nonneg _)) hA
    _ ≤ _ := by
      rw [mul_comm A]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one
        (Finset.card_le_card (Finset.erase_subset _ _))) hA

theorem homogeneous_product {ι : Type} [DecidableEq ι] {S : Finset ι} {β : ι → Word}
    (h : Sup N m B q x) (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hE : ∀ word : Word, 0 < word.length → word.length ≤ N → m ^ power word * r * ‖jet word q x‖ ≤ A)
    (hn : α.length ≤ N) (hs : ∑ j ∈ S, (β j).length ≤ α.length)
    (ht : ∑ j ∈ S, (β j).count none ≤ α.count none)
    (hp : ∀ j ∈ S, 0 < (β j).length) (hne : S.Nonempty) :
    m ^ power α * r * ∏ j ∈ S, ‖jet (β j) q x‖ ≤ B ^ S.card * A := by
  simpa only [sub_zero] using homogeneous_product_gain h hm hm₁ hr hA hE hn hs ht hp hne
    0 (by norm_num) (Weights.b_nonneg _ _ _) (Or.inl rfl)

variable {K : Set E} {D : ℝ}

private theorem count_block_homogeneous (α : Word) (c : OrderedFinpartition α.length) :
    ∑ i, (block α c i).count none = α.count none := by
  have e : ∀ l : Word, @List.count Index instBEqOfDecidableEq none l = l.count none := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.count_cons,beq_iff_eq] at ih ⊢
      rw [ih]
  simpa only [e] using sum_count α c none

theorem homogeneous_composition (h : Sup N m B q x)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hE : ∀ word : Word, 0 < word.length → word.length ≤ N → m ^ power word * r * ‖jet word q x‖ ≤ A)
    (hq : ContDiffAt ℝ ∞ q x)
    (hd : Derivatives K N D f) (hk : q x ∈ K)
    (ha : 0 < α.length) (hn : α.length ≤ N) :
    m ^ power α * r * ‖jet α (f ∘ q) x‖ ≤ cost N D B * A := by
  have hD := hd.pos
  have hB := zero_le_one.trans h.one
  have hw := mul_nonneg (Real.rpow_pos_of_pos hm (power α)).le hr
  rw [partition α hq (hd.smooth _ hk)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  refine le_trans (b := ∑ _c : OrderedFinpartition α.length, D * (B^N * A)) ?_ ?_
  · refine Finset.sum_le_sum fun c _ => ?_
    have hp := homogeneous_product (S := Finset.univ) (β := block α c) h hm hm₁ hr hA hE hn
      (sum_length α c).le (count_block_homogeneous α c).le (fun i _ => block_pos α c i)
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

/-- After subtracting the linear value derivative, each remaining term
has at least two differentiated factors. Keep one in weak energy and
retain nine tenths of the spacing weight before forming the pairing. -/
theorem nonlinear_weak_gain (h : Sup N m B q x)
    (hm : 0 < m) (hm₁ : m ≤ 1) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hE : ∀ word : Word, 0 < word.length → word.length ≤ N → m ^ power word * r * ‖jet word q x‖ ≤ A)
    (hq : ContDiffAt ℝ ∞ q x) (hd : Derivatives K N D (fderiv ℝ f))
    (hk : q x ∈ K) (hn : α.length ≤ N) (hbig : (9/10:ℝ) ≤ power α) :
    m ^ (power α - 9/10) * r * ‖nonlinear α f q x‖ ≤ (2:ℝ)^N * (cost N D B * A) := by
  have hD := hd.pos
  cases α with
  | nil =>
    have hf : power ([] : Word) = 0 := by norm_num [power,Weights.b,Weights.degree,Weights.s₀,Weights.sob]
    rw [hf] at hbig
    norm_num at hbig
  | cons i tail =>
    let w := m ^ (power (i::tail) - 9/10) * r
    have hw : 0 ≤ w := mul_nonneg (Real.rpow_nonneg hm.le _) hr
    have hB := zero_le_one.trans h.one
    let Z := fun a : Word × Word =>
      jet a.1 ((fderiv ℝ f) ∘ q) x (jet a.2 (step i q) x)
    have hblock (a : Word × Word) (ha : a ∈ Commutator.splits 1 tail) :
        w * ‖Z a‖ ≤ cost N D B * A := by
      obtain ⟨β,γ⟩ := a
      have ho := Commutator.order_of_split ha
      have hcount := Recovery.Product.split_time ha
      have hβ : 0 < β.length := by exact ho.1
      have hβN : β.length ≤ N := by simp only [List.length_cons] at hn; omega
      change w * ‖jet β ((fderiv ℝ f) ∘ q) x (jet γ (step i q) x)‖ ≤ _
      rw [partition β hq (hd.smooth _ hk), ContinuousLinearMap.sum_apply, ← jet_cons]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
      rw [Finset.mul_sum]
      have hterms : ∀ c : OrderedFinpartition β.length,
          w * ‖iteratedFDeriv ℝ c.length (fderiv ℝ f) (q x)
              (fun j => jet (block β c j) q x) (jet (i::γ) q x)‖ ≤ D * (B^N*A) := by
        intro c
        let ψ : Option (Fin c.length) → Word := fun j =>
          match j with
          | none => i::γ
          | some a => block β c a
        have hlen :
            ∑ j : Option (Fin c.length), (ψ j).length ≤ (i::tail).length := by
          rw [Fintype.sum_option]
          change (i::γ).length + (∑ j, (block β c j).length) ≤ _
          rw [sum_length β c]
          simp only [List.length_cons]
          omega
        have hct :
            ∑ j : Option (Fin c.length), (ψ j).count none ≤ (i::tail).count none := by
          rw [Fintype.sum_option]
          change (i::γ).count none + (∑ j, (block β c j).count none) ≤ _
          rw [count_block_homogeneous]
          rw [List.count_cons,List.count_cons]
          split <;> omega
        have hnz : ∀ j ∈ (Finset.univ : Finset (Option (Fin c.length))), 0 < (ψ j).length := by
          intro j _
          cases j with
          | none => simp [ψ]
          | some j => exact block_pos β c j
        have hcN : c.length + 1 ≤ N := by
          have hhi := c.length_le
          simp only [List.length_cons] at hn
          omega
        have hcp : 2 ≤ (Finset.univ : Finset (Option (Fin c.length))).card := by
          rw [Finset.card_univ,Fintype.card_option,Fintype.card_fin]
          have := c.length_pos hβ
          omega
        have hP := homogeneous_product_gain h hm hm₁ hr hA hE hn hlen hct hnz
          Finset.univ_nonempty (9/10) le_rfl hbig (Or.inr hcp)
        simp only [Finset.card_univ,Fintype.card_option,Fintype.card_fin,Fintype.prod_option] at hP
        let L := iteratedFDeriv ℝ c.length (fderiv ℝ f) (q x)
        let u := fun j => jet (block β c j) q x
        let v := jet (i::γ) q x
        have hnorm : ‖L u v‖ ≤ D*(‖v‖*∏ j, ‖u j‖) := calc
          _ ≤ ‖L u‖ * ‖v‖ := (L u).le_opNorm v
          _ ≤ (‖L‖ * ∏ j, ‖u j‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg _)
          _ = ‖L‖ * (‖v‖ * ∏ j, ‖u j‖) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hd.bound _ hk _ (Nat.le_of_succ_le hcN))
            (mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _))
        calc
          _ ≤ w*(D*(‖v‖*∏ j, ‖u j‖)) := mul_le_mul_of_nonneg_left hnorm hw
          _ = D*(w*(‖v‖*∏ j, ‖u j‖)) := by ring
          _ ≤ D*(B^N*A) := mul_le_mul_of_nonneg_left
            (hP.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one hcN) hA)) hd.pos
      refine (Finset.sum_le_sum fun c _ => hterms c).trans ?_
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cost,mul_assoc _ _ A,mul_assoc D]
      exact mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (f := fun j => (Fintype.card (OrderedFinpartition j) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hβN))) (by positivity)
    have hS := Recovery.Product.sum_le (Commutator.splits 1 tail) Z hw hblock
    have htN : tail.length ≤ N := by simp only [List.length_cons] at hn; omega
    have hc : ((Commutator.splits 1 tail).length:ℝ) ≤ (2:ℝ)^N := by
      exact_mod_cast (Recovery.Product.splits_length 1 tail).trans (Nat.pow_le_pow_right (by decide) htN)
    exact hS.trans (mul_le_mul_of_nonneg_right hc (by unfold cost; positivity))

end MHDFourCusp.MHD.PressureWord.Products

#print axioms MHDFourCusp.MHD.PressureWord.Products.homogeneous_composition

#print axioms MHDFourCusp.MHD.PressureWord.Products.nonlinear_weak_gain
