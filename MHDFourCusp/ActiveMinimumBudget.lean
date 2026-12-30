import Energy
import Continuation

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set

/-- The Dini rate at a changing minimum is the rate at an active label,
including when several active labels tie. Only those labels require
the lower compression inequality. -/
theorem activeRightRate
    {X : Type*} [TopologicalSpace X] [CompactSpace X] {J R : ℝ → X → ℝ}
    {m : ℝ → ℝ} {a b s κ S : ℝ} (h : Spacing.Slab J R m a b)
    (hs : s ∈ Ico a b)
    (hactive : ∀ z, J s z = m s → κ ≤ -R s z + S * m s) :
    ∃ ν, HasDerivWithinAt m ν (Ici s) s ∧ κ ≤ -ν + S * m s := by
  obtain ⟨z,hz,_,hν⟩ := Spacing.minimum_right_derivative h hs
  exact ⟨R s z,hν,hactive z hz⟩

/-- Keep the linear-in-minimum error before dividing. It becomes a
bounded term, rather than enlarging the critical branch-rate ratio. -/
theorem criticalRateAtRight
    {j m ν rate kp km L S : ℝ}
    (hm : 0 < m) (hj : m ≤ j) (hkm : 0 < km) (hkp : 0 ≤ kp)
    (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hactive : km ≤ -ν + S*m)
    (hpoint : rate ≤ kp + L * Real.sqrt j + S*j) :
    max 0 rate / j ≤ kp / km * (-ν / m) +
      L / Real.sqrt m + S * (1 + kp / km) := by
  have hjp := hm.trans_le hj
  have hsr := Real.sqrt_pos.mpr hm
  have hsj := Real.sqrt_pos.mpr hjp
  have hn : 0 ≤ kp + L * Real.sqrt j + S*j := by positivity
  have ht : max 0 rate ≤ kp + L * Real.sqrt j + S*j := max_le hn hpoint
  have hb : kp / j ≤ kp / m := div_le_div_of_nonneg_left hkp hm hj
  have hsqrt : L / Real.sqrt j ≤ L / Real.sqrt m :=
    div_le_div_of_nonneg_left hL hsr (Real.sqrt_le_sqrt hj)
  have h1 : kp / m ≤ (kp / km) * (-ν / m) + (kp / km)*S := by
    have hs : km / m ≤ (-ν + S*m) / m := div_le_div_of_nonneg_right hactive hm.le
    have hp := mul_le_mul_of_nonneg_left hs (div_nonneg hkp hkm.le)
    have h0 : (kp / km) * (km / m) = kp / m := by
      field_simp [hm.ne', hkm.ne'] <;> ring
    have hq : (kp / km) * ((-ν + S*m) / m) =
        (kp / km) * (-ν / m) + (kp / km)*S := by
      field_simp [hm.ne', hkm.ne'] <;> ring
    simpa only [h0, hq] using hp
  have hs' : L * Real.sqrt j / j = L / Real.sqrt j := by
    field_simp [hjp.ne', hsj.ne']
    rw [mul_assoc, Real.mul_self_sqrt hjp.le]
  calc
    _ ≤ (kp + L * Real.sqrt j + S*j) / j := div_le_div_of_nonneg_right ht hjp.le
    _ = kp / j + L / Real.sqrt j + S := by
      rw [add_div, add_div, hs', mul_div_cancel_right₀ _ hjp.ne']
    _ ≤ (kp / m + L / Real.sqrt m) + S :=
      add_le_add_right (add_le_add hb hsqrt) _
    _ ≤ _ := by linarith only [h1]

/-- A regular coefficient may itself cost a half-power. Its
compression effect at a minimum is then proportional to sqrt(m),
and after division it is still an integrable, not critical, term. -/
theorem criticalWeakRateAtRight
    {j m ν rate kp km L S W : ℝ}
    (hm : 0 < m) (hj : m ≤ j) (hkm : 0 < km) (hkp : 0 ≤ kp)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hactive : km ≤ -ν + S*m + W * Real.sqrt m)
    (hpoint : rate ≤ kp + (L+W) * Real.sqrt j + S*j) :
    max 0 rate / j ≤ kp / km * (-ν / m) +
      (L + (1 + kp / km) * W) / Real.sqrt m + S * (1 + kp / km) := by
  have ha : km ≤ -(ν - W * Real.sqrt m) + S*m := by
    linarith only [hactive]
  have hb := criticalRateAtRight hm hj hkm hkp (add_nonneg hL hW) hS ha hpoint
  refine hb.trans_eq ?_
  have hs : W * Real.sqrt m / m = W / Real.sqrt m := by
    field_simp [hm.ne', (Real.sqrt_pos.mpr hm).ne']
    rw [mul_assoc, Real.mul_self_sqrt hm.le]
  rw [neg_sub, sub_eq_add_neg, add_div, hs]
  ring

/-- Expansion of a nonminimizing label cannot introduce a critical
cost when the leading branch compresses there. Its positive rate
comes only from the two subordinate error terms. -/
theorem noncompressiveRateAtRight
    {j m rate L S : ℝ} (hm : 0 < m) (hj : m ≤ j)
    (hL : 0 ≤ L) (hS : 0 ≤ S)
    (hpoint : rate ≤ L*Real.sqrt j + S*j) :
    max 0 rate / j ≤ L / Real.sqrt m + S := by
  have hjp := hm.trans_le hj
  have hs := Real.sqrt_pos.mpr hjp
  have H := max_le (show 0 ≤ L*Real.sqrt j + S*j by positivity) hpoint
  have hQ : L * Real.sqrt j / j = L / Real.sqrt j := by
    field_simp [hjp.ne', hs.ne']
    rw [mul_assoc, Real.mul_self_sqrt hjp.le]
  calc
    _ ≤ (L * Real.sqrt j + S * j) / j := div_le_div_of_nonneg_right H hjp.le
    _ = L / Real.sqrt j + S := by rw [add_div, hQ, mul_div_cancel_right₀ _ hjp.ne']
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hL (Real.sqrt_pos.mpr hm)
      (Real.sqrt_le_sqrt hj)) _

/-- A cutwise regular bound is sufficient: it need not improve from
`m^(-1/2)` to `J^(-1/2)` away from the minimizing set. -/
theorem minimumWeightedRates
    {j m ν rate kp km L S W : ℝ}
    (hm : 0 < m) (hj : m ≤ j) (hkm : 0 < km) (hkp : 0 ≤ kp)
    (hL : 0 ≤ L) (hS : 0 ≤ S) (hW : 0 ≤ W)
    (hactive : km ≤ -ν + S*m + W * Real.sqrt m)
    (hupper : rate ≤ kp + L * Real.sqrt j + (S + W/Real.sqrt m)*j)
    (hlower : -rate ≤ L * Real.sqrt j + (S + W/Real.sqrt m)*j) :
    (max 0 rate / j ≤ kp / km * (-ν / m) +
      (L + (1 + kp/km)*W) / Real.sqrt m + S*(1 + kp/km)) ∧
    max 0 (-rate) / j ≤ (L+W)/Real.sqrt m + S := by
  have hp : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hsq : W / Real.sqrt m * m = W * Real.sqrt m := by
    rw [div_mul_eq_mul_div, div_eq_iff hp.ne', mul_assoc, Real.mul_self_sqrt hm.le]
  have ha : km ≤ -ν + (S + W/Real.sqrt m)*m := by
    rwa [add_mul, hsq, ← add_assoc]
  have hs : 0 ≤ S + W/Real.sqrt m := add_nonneg hS (div_nonneg hW hp.le)
  constructor
  · refine (criticalRateAtRight hm hj hkm hkp hL hs ha hupper).trans_eq ?_
    ring
  · refine (noncompressiveRateAtRight hm hj hL hs hlower).trans_eq ?_
    ring

/-- Keep the sign-safe leading coefficient when compression changes
sign. The negative-rate part will be paid as a separate remainder. -/
theorem signedTestingSplit {P E δ rate : ℝ}
    (hpos : P ≤ (1+δ)*E) (hneg : -P ≤ (1+δ)*E) :
    rate*P ≤ max 0 rate*((1+δ)*E) + max 0 (-rate)*((1+δ)*E) := by
  by_cases hr : 0 ≤ rate
  · rw [max_eq_right hr, max_eq_left (neg_nonpos.mpr hr), zero_mul, add_zero]
    exact mul_le_mul_of_nonneg_left hpos hr
  · have hn := (lt_of_not_ge hr).le
    rw [max_eq_left hn, max_eq_right (neg_nonneg.mpr hn), zero_mul, zero_add]
    calc
      _ = (-rate)*(-P) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hneg (neg_nonneg.mpr hn)

/-- Feed the existing highest-order signed estimate with the actual
minimum rate. The time letter count in its principal term is exact;
only the integrable errors are enlarged to the full order. -/
theorem signedPointBudgetFromSplit
    {r w U B R n N : ℝ}
    (hU : 0 ≤ U) (hB : 0 ≤ B) (hw : 0 ≤ w) (hn : 0 ≤ n) (hN : n ≤ N)
    (hr : r ≤ R*w+B)
    (hweight : R ≤ 21/20) :
    (2*n*r)*U ≤ (2*(21/20)*n*w)*U + (2*N*B)*U := by
  have hcoef : 2*n*r ≤ 2*(21/20)*n*w + 2*N*B := by
    calc
      _ ≤ 2*n*(R*w+B) := mul_le_mul_of_nonneg_left hr (mul_nonneg (by norm_num) hn)
      _ = 2*n*(R*w)+2*n*B := by ring
      _ ≤ 2*n*((21/20)*w)+2*N*B := add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hweight hw)
          (mul_nonneg (by norm_num) hn))
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN (by norm_num)) hB)
      _ = _ := by ring
  calc
    _ ≤ (2*(21/20)*n*w + 2*N*B)*U := mul_le_mul_of_nonneg_right hcoef hU
    _ = _ := by ring

/-- From the actual minimum calculus, obtain a clock on every
regular prefix without imposing an all-label compression lower bound.
The cap is propagated from the entrance, rather than assumed. -/
theorem clockOfActiveRate
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {J R : ℝ → X → ℝ} {m : ℝ → ℝ} {a b κ S W room c : ℝ}
    (h : Spacing.Slab J R m a b) (hab : a ≤ b) (hc : 0 < c)
    (hS : 0 ≤ S) (hW : 0 ≤ W) (hcap : c + S*room + W*Real.sqrt room ≤ κ)
    (hentry : m a < room) (hinit : m a ≤ 1)
    (hpos : ∀ s ∈ Icc a b, ∀ z, 0 < J s z)
    (hactive : ∀ s ∈ Ico a b, m s ≤ room →
      ∀ z, J s z = m s → κ ≤ -R s z + S*m s + W*Real.sqrt (m s)) :
    Time.Clock m a b c ∧ ∀ s ∈ Icc a b, m s < room := by
  have hcont := Spacing.continuous_min h
  have hsmall (s : ℝ) (hs : s ∈ Ico a b) (hroom : m s ≤ room) :
      ∃ ν, HasDerivWithinAt m ν (Ici s) s ∧ ν ≤ -c := by
    obtain ⟨z,hz,_,hd⟩ := Spacing.minimum_right_derivative h hs
    have hr := hactive s hs hroom z hz
    have hmul := mul_le_mul_of_nonneg_left hroom hS
    have hsqrt := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hroom) hW
    exact ⟨R s z,hd, by linarith only [hr,hcap,hmul,hsqrt]⟩
  have hbound : ∀ s ∈ Icc a b, m s < room := by
    have hov := Continuation.first_contact (g := fun s => m s - room)
      (hcont.sub continuousOn_const) (sub_neg.mpr hentry)
      (by
        intro t ht hpre
        have hdec : m t ≤ m a :=
          Time.nonincrease ht.1 (hcont.mono (Icc_subset_Icc_right ht.2)) (by
            intro s hs
            have ht' : s ∈ Ico a b := ⟨hs.1, hs.2.trans_le ht.2⟩
            obtain ⟨ν,hν,hr⟩ := hsmall s ht'
              (sub_nonpos.mp (hpre s (Ico_subset_Icc_self hs)))
            exact ⟨ν,hν,hr.trans (neg_nonpos.mpr hc.le)⟩)
        exact sub_neg.mpr (hdec.trans_lt hentry))
    exact fun s hs => sub_neg.mp (hov s hs)
  refine ⟨⟨hab,hc,hcont,?_,hinit,?_⟩,hbound⟩
  · intro s hs
    obtain ⟨z,hz⟩ := (h.least s hs).1
    exact (hpos s hs z).trans_eq hz
  · intro s hs
    exact hsmall s hs (hbound s (Ico_subset_Icc_self hs)).le

/-- Use separate primitives for the half-power and the stronger
integrable losses. This retains their actual entrance-spacing gains
instead of replacing all powers by the worst one. -/
theorem gronwallDistinctClockLosses {ι : Type*}
    {m E : ℝ → ℝ} {a b c : ℝ} (w : Time.Clock m a b c)
    (T : Finset ι) (K θ : ι → ℝ)
    (hθ : ∀ i ∈ T, θ i < 1) (hK : ∀ i ∈ T, 0 ≤ K i)
    (hE : ContinuousOn E (Icc a b)) (hpos : ∀ s ∈ Icc a b, 0 ≤ E s)
    (hd : ∀ s ∈ Ico a b, ∃ d, HasDerivWithinAt E d (Ici s) s ∧
      d ≤ (∑ i ∈ T, K i * m s ^ (-θ i)) * E s) :
    E b ≤ Real.exp (∑ i ∈ T, Time.potential (θ i) (K i) c (m a)) * E a := by
  classical
  let P := fun s => ∑ i ∈ T, Time.potential (θ i) (K i) c (m s)
  have hP : ContinuousOn P (Icc a b) :=
    continuousOn_finset_sum T fun i hi => w.continuousPotential (hθ i hi) (K i)
  have hdec := Time.nonincrease w.ordered (hP.rexp.mul hE) (by
    intro s hs
    obtain ⟨d,hEd,hEb⟩ := hd s hs
    have hp (i : T) := w.potentialRate (hθ i i.property) (hK i i.property) s hs
    let v (i : ι) := if hi : i ∈ T then (hp ⟨i,hi⟩).choose else 0
    have hv (i) (hi : i ∈ T) : HasDerivWithinAt
        (fun r => Time.potential (θ i) (K i) c (m r)) (v i) (Ici s) s ∧
        v i ≤ -(K i * m s ^ (-θ i)) := by
      simpa only [v, dif_pos hi] using (hp ⟨i,hi⟩).choose_spec
    have hPd : HasDerivWithinAt P (∑ i ∈ T, v i) (Ici s) s :=
      HasDerivWithinAt.sum fun i hi => (hv i hi).1
    have hsum : (∑ i ∈ T, v i) ≤ -(∑ i ∈ T, K i * m s ^ (-θ i)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_le_sum fun i hi => (hv i hi).2
    refine ⟨_, hPd.exp.mul hEd,?_⟩
    have hsign : (∑ i ∈ T, v i) * E s + d ≤ 0 := by
      linarith only [hEb, mul_le_mul_of_nonneg_right hsum (hpos s (Ico_subset_Icc_self hs))]
    rw [mul_assoc, ← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) hsign)
  have hp : 0 ≤ P b := Finset.sum_nonneg fun i hi => ((w.bounds (hθ i hi) (hK i hi)).1)
  change Real.exp (P b) * E b ≤ Real.exp (P a) * E a at hdec
  exact (le_mul_of_one_le_left (hpos b (right_mem_Icc.mpr w.ordered))
    (Real.one_le_exp hp)).trans hdec

end MHDFourCusp.MHD.PressureWord.Top
