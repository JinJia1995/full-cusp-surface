import SquareRoot

/-!
# Square-root gradient bound on the entire label interval

If J' points out at the two ends, the descending Taylor step of
length |J'|/B stays inside the interval. An upper bound for J'' is
enough. There is no lower spacing assumption at the endpoints.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.PressureAlgebra
open Cusp Set

variable {f g k : ℝ → ℝ} {a b B : ℝ}

private theorem descent (hb : 0 ≤ b) (hB : 0 < B) (hn : g 0 < 0)
    (he : 0 ≤ g b) (hp : ∀ z ∈ Icc 0 b, 0 ≤ f z)
    (hf : ∀ z ∈ Icc 0 b, HasDerivAt f (g z) z)
    (hg : ∀ z ∈ Icc 0 b, HasDerivAt g (k z) z)
    (hk : ∀ z ∈ Ioo 0 b, k z ≤ B) :
    g 0 ^ 2 ≤ 2 * B * f 0 := by
  have hb' : 0 < b := hb.lt_of_ne fun e => (not_le.mpr hn) (e.symm ▸ he)
  obtain ⟨z,hz,hd⟩ := exists_hasDerivAt_eq_slope g k hb'
    (HasDerivAt.continuousOn hg) (fun z hz => hg z (Ioo_subset_Icc_self hz))
  rw [sub_zero] at hd
  have hs := (div_le_iff₀ hb').mp (hd.symm.trans_le (hk z hz))
  have ht : -g 0 / B ≤ b := (div_le_iff₀ hB).mpr (by linarith only [hs,he])
  have hi := Icc_subset_Icc_right (a := (0:ℝ)) ht
  have hl := div_pos (neg_pos.mpr hn) hB
  have h := SquareRoot.taylor_upper hl (fun z hz => hf z (hi hz))
    (fun z hz => hg z (hi hz)) (fun z hz => hk z ⟨hz.1,hz.2.trans_le ht⟩)
  have ht' := (hp _ ⟨hl.le,ht⟩).trans h
  have eq : f 0 + -g 0 / B * g 0 + B / 2 * (-g 0 / B)^2 =
      (2 * B * f 0 - g 0 ^ 2) / (2 * B) := by field_simp; ring
  rw [eq] at ht'
  rw [le_div_iff₀ (by positivity),zero_mul] at ht'
  exact sub_nonneg.mp ht'

/-- The sign assumptions include stationary endpoints. -/
theorem label_gradient (ha : a ≤ 0) (hb : 0 ≤ b) (hB : 0 < B)
    (hl : g a ≤ 0) (hr : 0 ≤ g b) (hp : ∀ z ∈ Icc a b, 0 ≤ f z)
    (hf : ∀ z ∈ Icc a b, HasDerivAt f (g z) z)
    (hg : ∀ z ∈ Icc a b, HasDerivAt g (k z) z)
    (hk : ∀ z ∈ Icc a b, k z ≤ B) :
    |g 0| ≤ Real.sqrt (2 * B) * Real.sqrt (f 0) := by
  rw [← Real.sqrt_mul (by positivity),Real.le_sqrt (abs_nonneg _)
      (mul_nonneg (by positivity) (hp _ ⟨ha,hb⟩)),sq_abs]
  rcases lt_trichotomy (g 0) 0 with hn|hn|hn
  · have hi := Icc_subset_Icc_left (b := b) ha
    exact descent hb hB hn hr (fun z hz => hp z (hi hz))
      (fun z hz => hf z (hi hz)) (fun z hz => hg z (hi hz))
      (fun z hz => hk z (hi (Ioo_subset_Icc_self hz)))
  · rw [hn,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (hp _ ⟨ha,hb⟩)
  · have hi (z) (hz : z ∈ Icc 0 (-a)) : -z ∈ Icc a b :=
      ⟨le_neg.mpr hz.2,(neg_nonpos.mpr hz.1).trans hb⟩
    simpa using descent (f := fun z => f (-z)) (g := fun z => -g (-z))
      (k := fun z => k (-z)) (neg_nonneg.mpr ha) hB (by simpa using hn)
      (by simpa using hl) (fun z hz => hp _ (hi z hz))
      (fun z hz => by simpa using (hf _ (hi z hz)).comp z (hasDerivAt_id' z).neg)
      (fun z hz => by simpa using ((hg _ (hi z hz)).comp z (hasDerivAt_id' z).neg).neg)
      (fun z hz => hk _ (hi z (Ioo_subset_Icc_self hz)))

end MHDFourCusp.PressureAlgebra
end
