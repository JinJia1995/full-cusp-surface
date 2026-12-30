import MHDFourCusp.ShortResidualSlots13
import MHDFourCusp.PressureRetainedSpare
import MHDFourCusp.WeightedMonomial

/-! A single bad partition term in the original lower column norm. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Products
open Cusp Chain Weights
open scoped BigOperators

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q : Point → E} {x : Point} {μ ε B K T : ℝ} {N : ℕ}
  {ι : Type} [DecidableEq ι] {S : Finset ι} {b : ι → Word} {g : ι → ℝ}
  {α : Word} {j k : ι}

theorem bad_monomial_paid (hS : Sup N μ B q x)
    (hm : 0 < μ) (hμ : μ ≤ 1) (he : 0 < ε) (hK : 1 ≤ K) (hT : 0 ≤ T)
    (hscale : μ ^ (1/10 : ℝ) ≤ K*ε)
    (hj : j ∈ S) (hk : k ∈ S) (hne : j ≠ k) (hkpos : 0 < (b k).length)
    (hn : α.length ≤ N)
    (hlen : ∑ l ∈ S, (b l).length ≤ α.length + 1)
    (htime : ∑ l ∈ S, (b l).count none ≤ α.count none)
    (horder : ∀ l ∈ S, (b l).length ≤ α.length)
    (hg : ∀ l ∈ S, 0 ≤ g l)
    (hjet : ∀ l ∈ S, 0 < (b l).length → g l ≤ ‖jet (b l) q x‖)
    (hzero : ∀ l ∈ S, (b l).length = 0 → g l ≤ B)
    (hpool : ∀ l ∈ S, 0 < (b l).length →
      μ ^ power (b l) * ‖jet (b l) q x‖ ≤ T)
    (hsmall : ∀ l ∈ S, (l = j ∨ l = k) → (b l).length ≤ 13 → g l ≤ B*ε) :
    ε⁻¹ * (μ ^ power α * ∏ l ∈ S, g l) ≤ K * (T * B^(S.card+1)) := by
  have hB := zero_le_one.trans hS.one
  have hl (l : ι) (hlS : l ∈ S) (hl14 : (b l).length < 14) : g l ≤ B := by
    by_cases hp : 0 < (b l).length
    · exact (hjet l hlS hp).trans
        (hS.low _ hp (by simpa [sob] using hl14) ((horder l hlS).trans hn))
    · exact hzero l hlS (by omega)
  have hPoolG (i : ι) (hi : i ∈ S) (hn' : 0 < (b i).length) : μ^power (b i)*g i ≤ T :=
    (mul_le_mul_of_nonneg_left (hjet i hi hn') (Real.rpow_nonneg hm.le _)).trans (hpool i hi hn')
  have hTimeOne (i : ι) (hi : i ∈ S) : (b i).count none ≤ α.count none :=
    (Finset.single_le_sum (f := fun l => (b l).count none) (fun _ _ => Nat.zero_le _) hi).trans htime
  let H := Selection.high S (fun l => (b l).length) 3
  have hHS : H ⊆ S := Finset.filter_subset _ _
  rcases lt_or_ge H.card 2 with hh | hh
  · have hc : (S.filter fun l => 14 ≤ (b l).length).card < 2 := by
      simpa only [H, Selection.high, sob] using hh
    obtain ⟨i,hi,hip,hiLow,hs⟩ := DotMHD.retain_low_residual13 S
      (fun l => (b l).length) hj hk hne hkpos hc
    obtain ⟨l,hlE,hlε⟩ : ∃ l ∈ S.erase i, g l ≤ B*ε := by
      rcases hs with ⟨hji,hjs⟩ | ⟨hki,hks⟩
      · exact ⟨j,Finset.mem_erase.mpr ⟨hji,hj⟩,hsmall j hj (Or.inl rfl) hjs⟩
      · exact ⟨k,Finset.mem_erase.mpr ⟨hki,hk⟩,hsmall k hk (Or.inr rfl) hks⟩
    have hpow : power (b i) ≤ power α :=
      b_mono _ (Nat.cast_le.mpr (horder i hi)) (Nat.cast_le.mpr (hTimeOne i hi))
    have hpay := DotMHD.WeightedMonomial.pay_short hi hlE hg hm hμ he hpow
      (hPoolG i hi hip) hlε (fun l h' =>
        hl l (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h'))
          (hiLow l (Finset.mem_of_mem_erase h')))
    refine hpay.trans ?_
    have hcard := Finset.card_le_card
      ((Finset.erase_subset l (S.erase i)).trans (Finset.erase_subset i S))
    calc
      _ = T * B^(((S.erase i).erase l).card+1) := by rw [pow_succ]; ring
      _ ≤ T * B^(S.card+1) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hS.one (Nat.succ_le_succ hcard)) hT
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hK
  · have hh' : ∀ l ∈ H, 7 * sob 3 ≤ (b l).length := fun l h => (Finset.mem_filter.mp h).2
    obtain ⟨i,hi⟩ : H.Nonempty := Finset.card_pos.mp (by omega)
    have hi' : 0 < (b i).length := by have := hh' i hi; simp [sob] at this; omega
    have hL := (Finset.sum_le_sum_of_subset_of_nonneg hHS (fun _ _ _ => Nat.zero_le _)).trans hlen
    have hC := (Finset.sum_le_sum_of_subset_of_nonneg hHS (fun _ _ _ => Nat.zero_le _)).trans
      (htime.trans (Nat.le_succ _))
    have hH := retained_spare hS hm hμ hh hn hL hC hh' hi hT (hpool i (hHS hi) hi')
    have hHigh : μ^power α * (∏ l ∈ H, g l) ≤ T * B^(H.erase i).card * μ^2 :=
      (mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun l h => hg l (hHS h))
        (fun l h => hjet l (hHS h) (by have := hh' l h; simp [sob] at this; omega)))
        (Real.rpow_nonneg hm.le _)).trans hH
    have hLow : (∏ l ∈ S \ H, g l) ≤ B^(S \ H).card := by
      rw [← Finset.prod_const]
      apply Finset.prod_le_prod
      · intro l h; exact hg l (Finset.mem_sdiff.mp h).1
      · intro l h
        have hh0 := Finset.mem_sdiff.mp h
        exact hl l hh0.1 (lt_of_not_ge fun hn' => hh0.2
          (Finset.mem_filter.mpr ⟨hh0.1,by simpa [sob] using hn'⟩))
    have hprod : μ^power α * (∏ l ∈ S, g l) ≤ μ^2 * (T * B^(S.card+1)) := by
      rw [← Finset.prod_sdiff hHS]
      have hh0 := mul_le_mul hHigh hLow
        (Finset.prod_nonneg fun l h => hg l (Finset.mem_sdiff.mp h).1) (by positivity)
      have hcard : (H.erase i).card + (S \ H).card ≤ S.card+1 := by
        have hx := Finset.card_sdiff_add_card_eq_card hHS
        have hy := Finset.card_le_card (Finset.erase_subset i H)
        omega
      calc
        _ = (μ^power α * (∏ l ∈ H, g l)) * (∏ l ∈ S \ H, g l) := by ring
        _ ≤ (T * B^(H.erase i).card * μ^2) * B^(S \ H).card := hh0
        _ = μ^2 * (T * B^((H.erase i).card+(S \ H).card)) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS.one hcard) hT) (by positivity)
    exact (mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr he.le)).trans
      (DotMHD.cancel_inverse hm hμ he (by positivity) hscale)

end MHDFourCusp.MHD.PressureWord.Products
