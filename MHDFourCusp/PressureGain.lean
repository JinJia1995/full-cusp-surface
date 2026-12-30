import Continuation

/-!
# The gain on a short pressure strip

The minimum need only have a right derivative. We keep its entrance
value in the primitive, including when the compression rate tends to zero.
The energy and the low derivatives have different powers of the minimum.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.ShortStrip
open Cusp Set Filter Topology

variable {μ E W : ℝ → ℝ} {a b c c₀ A K L ε s : ℝ}

structure Scale (μ : ℝ → ℝ) (a c₀ A c ε : ℝ) : Prop where
  pos : 0 < ε
  upper : 0 ≤ A
  speed : 0 < c
  entrance : μ a ≤ A * ε^51
  fall : c * ε ≤ c₀

/-- The spacing reserve in the short strip pays an inverse amplitude
in a high supremum factor, without using a lower bound for the minimum. -/
theorem reserve_tenth (h : Scale μ a c₀ A c ε) (hm : 0 ≤ μ s)
    (hs : μ s ≤ μ a) (hu : ε ≤ 1) :
    (μ s) ^ ((1:ℝ)/10) ≤ A ^ ((1:ℝ)/10) * ε := by
  have hp : (0:ℝ) ≤ 1/10 := by norm_num
  calc
    (μ s) ^ ((1:ℝ)/10) ≤ (A * ε ^ 51) ^ ((1:ℝ)/10) :=
      Real.rpow_le_rpow hm (hs.trans h.entrance) hp
    _ = A ^ ((1:ℝ)/10) * ε ^ ((51:ℝ)/10) := by
      rw [Real.mul_rpow h.upper (pow_nonneg h.pos.le _), ← Real.rpow_natCast_mul h.pos.le]
      norm_num
    _ ≤ A ^ ((1:ℝ)/10) * ε := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg h.upper _)
      calc
        ε ^ ((51:ℝ)/10) ≤ ε ^ (1:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h.pos hu (by norm_num)
        _ = ε := Real.rpow_one ε

/-- The factor in front of the power of ε does not depend on the exit
spacing. In particular ε⁻⁴ is still admissible at exponent 9/10. -/
def price (A c K s : ℝ) := K / (c * (1-s)) * A ^ (1-s)

theorem power (h : Scale μ a c₀ A c ε) (hm : 0 ≤ μ a)
    (hk : 0 ≤ K) (hs : s < 1) (d : ℕ) :
    Time.potential s (K / ε^d) c₀ (μ a) ≤
      price A c K s * ε ^ (51*(1-s) - (d:ℝ) - 1) := by
  have he := h.pos
  have ha := h.upper
  have hc := h.speed
  have hp := sub_pos.mpr hs
  have hd := mul_pos (mul_pos hc he) hp
  refine (mul_le_mul
      (div_le_div_of_nonneg_left (div_nonneg hk (pow_pos he d).le) hd
        (mul_le_mul_of_nonneg_right h.fall hp.le))
      (Real.rpow_le_rpow hm h.entrance hp.le) (Real.rpow_nonneg hm _)
      (div_nonneg (div_nonneg hk (pow_pos he d).le) hd.le)).trans_eq ?_
  unfold price
  rw [Real.mul_rpow ha (pow_pos he _).le, ← Real.rpow_natCast_mul he.le,
    Real.rpow_sub he, Real.rpow_sub he, Real.rpow_one, Real.rpow_natCast]
  norm_num
  field_simp
  ring

def high (A c K ε : ℝ) := price A c K (9/10) * ε ^ ((1:ℝ)/10)
def low (A c L ε : ℝ) := price A c L (1/2) * ε ^ ((49:ℝ)/2)

theorem high_bound (h : Scale μ a c₀ A c ε) (hm : 0 ≤ μ a) (hk : 0 ≤ K) :
    Time.potential (9/10) (K / ε^4) c₀ (μ a) ≤ high A c K ε := by
  simpa only [high, show 51*(1-(9:ℝ)/10) - (4:ℕ) - 1 = 1/10 by norm_num]
    using power h hm hk (show (9:ℝ)/10 < 1 by norm_num) 4

theorem low_bound (h : Scale μ a c₀ A c ε) (hm : 0 ≤ μ a) (hl : 0 ≤ L) :
    Time.potential (1/2) L c₀ (μ a) ≤ low A c L ε := by
  simpa only [low, Nat.cast_zero, sub_zero, pow_zero, div_one, show 51*(1-(1:ℝ)/2) - 1 = 49/2 by norm_num]
    using power h hm hl (show (1:ℝ)/2 < 1 by norm_num) 0

/-- Restriction at the right endpoint preserves the rate assumption.
No differentiability at the last point is needed. -/
theorem restrict (w : Time.Clock μ a b c₀) {t : ℝ} (ht : t ∈ Icc a b) :
    Time.Clock μ a t c₀ :=
  ⟨ht.1,w.rate,w.cont.mono (Icc_subset_Icc_right ht.2),
   fun _ hs => w.pos _ ⟨hs.1,hs.2.trans ht.2⟩,w.initial,
   fun _ hs => w.falls _ ⟨hs.1,hs.2.trans_le ht.2⟩⟩

theorem drift (w : Time.Clock μ a b c₀) (h : Scale μ a c₀ A c ε)
    (hl : 0 ≤ L) (he : ContinuousOn E (Icc a b))
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt E v (Ici t) t ∧
      |v| ≤ L * μ t ^ (-(1:ℝ)/2)) :
    |E b - E a| ≤ low A c L ε := by
  have hs : (1:ℝ)/2 < 1 := by norm_num
  have hn := (w.bounds hs hl).1
  have hi := low_bound h (w.pos a (left_mem_Icc.mpr w.ordered)).le hl
  have hu := Time.additive w hs hl he (by
    intro t ht
    obtain ⟨v,hv,ho⟩ := hd t ht
    exact ⟨v,hv,by simpa only [neg_div] using (le_abs_self v).trans ho⟩)
  have hd' := Time.additive w hs hl he.neg (by
    intro t ht
    obtain ⟨v,hv,ho⟩ := hd t ht
    exact ⟨-v,hv.neg,by simpa only [neg_div] using (neg_le_abs v).trans ho⟩)
  exact abs_le.mpr ⟨by linarith only [hd',hn,hi], by linarith only [hu,hn,hi]⟩

/-- Simultaneously improve an arbitrary positive energy margin and the
ε⁵ tolerance of the entrance jets, once the constants have been fixed. -/
theorem small (A c K L : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, high A c K ε < r ∧ low A c L ε < ε^5 := by
  have aux (p H : ℝ) (hp : 0 < p) {δ : ℝ} (hd : 0 < δ) :
      ∀ᶠ x : ℝ in 𝓝[>] 0, H * x ^ p < δ := by
    have ht : Tendsto (fun x : ℝ => H * x ^ p) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Real.zero_rpow hp.ne',mul_zero] using
        (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
          ((continuous_const.mul (Real.continuous_rpow_const hp.le)).tendsto (0:ℝ))
          (f := fun x : ℝ => H * x ^ p))
    exact ht.eventually_lt_const hd
  filter_upwards [aux (1/10) (price A c K (9/10)) (by norm_num) hr,
    aux (39/2) (price A c L (1/2)) (by norm_num) zero_lt_one,
    self_mem_nhdsWithin] with ε hh hl he
  change 0 < ε at he
  refine ⟨hh,?_⟩
  unfold low
  rw [show (49:ℝ)/2 = 39/2 + (↑(5:ℕ) : ℝ) by norm_num, Real.rpow_add he,
    Real.rpow_natCast, ← mul_assoc]
  exact mul_lt_of_lt_one_left (pow_pos he _) hl

/-- On a closed prefix the energy estimate is only required as long as
both trial bounds hold. We use a continuous majorant of the changes of
the low jets, so derivatives of a maximizing point are unnecessary. -/
theorem improve {ι : Type*} {U : ι → ℝ → ℝ} {M : ℝ}
    (h : Scale μ a c₀ A c ε) (hk : 0 ≤ K) (hl : 0 ≤ L)
    (hi : E a + high A c K ε < M) (ho : low A c L ε < ε^5)
    (ce : ContinuousOn E (Icc a b)) (cw : ContinuousOn W (Icc a b))
    (cu : ∀ i, ContinuousOn (U i) (Icc a b))
    (env : ∀ t ∈ Icc a b, ∀ r, (∀ i, |U i t - U i a| ≤ r) → W t ≤ r)
    (step : ∀ t ∈ Icc a b, (∀ z ∈ Icc a t, E z ≤ M ∧ W z ≤ ε^5) →
       Time.Clock μ a t c₀ ∧
       (∀ z ∈ Ico a t, ∃ v, HasDerivWithinAt E v (Ici z) z ∧
         v ≤ K / ε^4 * μ z ^ (-(9:ℝ)/10)) ∧
       ∀ i, ∀ z ∈ Ico a t, ∃ v, HasDerivWithinAt (U i) v (Ici z) z ∧
         |v| ≤ L * μ z ^ (-(1:ℝ)/2)) :
    ∀ t ∈ Icc a b, E t ≤ E a + high A c K ε ∧ W t ≤ low A c L ε ∧
      ∀ i, |U i t - U i a| ≤ low A c L ε := by
  by_cases hab : a ≤ b
  case neg => exact fun _ ht => (hab (ht.1.trans ht.2)).elim
  let g := fun z => max (E z - M) (W z - ε^5)
  have cg : ContinuousOn g (Icc a b) := by
    rw [continuousOn_iff_continuous_restrict]
    exact ((continuousOn_iff_continuous_restrict.mp ce).sub (continuous_const (y := M))).max
      ((continuousOn_iff_continuous_restrict.mp cw).sub (continuous_const (y := ε^5)))
  have ha := left_mem_Icc.mpr hab
  have hwe := env a ha 0 (by simp)
  have he := h.pos
  have hn : 0 ≤ high A c K ε := by
    have hc := h.speed
    have hu := h.upper
    unfold high price
    exact mul_nonneg (mul_nonneg (div_nonneg hk (mul_pos hc (by norm_num)).le)
      (Real.rpow_nonneg hu _)) (Real.rpow_nonneg he.le _)
  have init : g a < 0 :=
    max_lt (sub_neg.mpr ((le_add_of_nonneg_right hn).trans_lt hi))
      (sub_neg.mpr (hwe.trans_lt (pow_pos he _)))
  have better (t : ℝ) (ht : t ∈ Icc a b) (hg : ∀ z ∈ Icc a t, g z ≤ 0) :
      E t ≤ E a + high A c K ε ∧ W t ≤ low A c L ε ∧
        ∀ i, |U i t - U i a| ≤ low A c L ε := by
    obtain ⟨w,dE,dU⟩ := step t ht (fun z hz =>
      let hp := max_le_iff.mp (hg z hz)
      ⟨sub_nonpos.mp hp.1,sub_nonpos.mp hp.2⟩)
    have hu := fun i => drift w h hl ((cu i).mono (Icc_subset_Icc_right ht.2)) (dU i)
    refine ⟨?_,env _ ht _ hu,hu⟩
    have hp : 0 ≤ K / ε^4 := div_nonneg hk (pow_pos he _).le
    have hs : (9:ℝ)/10 < 1 := by norm_num
    have h₁ := Time.additive w hs hp (ce.mono (Icc_subset_Icc_right ht.2)) (by
      simpa only [neg_div] using dE)
    have h₂ := (w.bounds hs hp).1
    have h₃ := high_bound h (w.pos a (left_mem_Icc.mpr ht.1)).le hk
    linarith only [h₁,h₂,h₃]
  have good := Continuation.first_contact cg init (fun t ht hg =>
    let h' := better t ht hg
    max_lt (sub_neg.mpr (h'.1.trans_lt hi)) (sub_neg.mpr (h'.2.1.trans_lt ho)))
  intro t ht
  exact better _ ht (fun z hz => (good z ⟨hz.1,hz.2.trans ht.2⟩).le)

end MHDFourCusp.ShortStrip
end
