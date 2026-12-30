import TimePoint
import Mathlib.Tactic.FieldSimp

/-!
# Paying for a shrinking spatial cell

The loss 1/W for W = √volume is charged before closing the two jet
estimates.  With W ≥ δ ε, the raw drift still has seventeen powers
of amplitude to spare and the high window has two. Neither the time
interval nor the cell is chosen before the amplitude threshold.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000

noncomputable section
namespace MHDFourCusp.MaterialShrink
open Cusp Set Filter Topology

theorem small_scales {C E δ H c₀ : ℝ} (hC : 0 ≤ C) (hd : 0 < δ)
    (hH : 0 ≤ H) (hc₀ : 0 < c₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ W c m : ℝ, δ*ε ≤ W → c₀*ε ≤ c → 0 ≤ m → m ≤ H*ε^50 →
      let A := C * Real.sqrt E / W
      (2*A/c)*Real.sqrt m ≤ ε*ε^5 ∧ m^(1/10:ℝ)*A ≤ ε*ε := by
  let K := C*Real.sqrt E / δ
  have hK : 0 ≤ K := by unfold K; positivity
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, (2*K*Real.sqrt H/c₀) * ε^17 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul (continuous_id.pow 17)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  have h2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, H^(1/10:ℝ)*K * ε^2 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      ((continuous_const.mul (continuous_id.pow 2)).continuousAt.eventually_lt
        continuousAt_const (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1, h2] with ε he hε hε'
  change 0 < ε at he
  intro W c m hW hc hm hcap A
  have hA : 0 ≤ A := div_nonneg (by positivity) ((mul_pos hd he).trans_le hW).le
  have ha : A ≤ K/ε := by
    unfold A K
    rw [div_div]
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos hd he) hW
  constructor
  · have hs : Real.sqrt m ≤ Real.sqrt H*ε^25 := by
      have h := Real.sqrt_le_sqrt hcap
      rw [Real.sqrt_mul hH,show ε^50=(ε^25)^2 by ring,Real.sqrt_sq (pow_nonneg he.le _)] at h
      exact h
    calc
      _ ≤ (2*(K/ε)/(c₀*ε))*(Real.sqrt H*ε^25) :=
        mul_le_mul (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha zero_le_two)
          (mul_pos hc₀ he) hc) hs (Real.sqrt_nonneg _) (by positivity)
      _ = ((2*K*Real.sqrt H/c₀)*ε^17)*(ε*ε^5) := by
        field_simp [he.ne',hc₀.ne']; ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hε.le (mul_nonneg he.le (pow_nonneg he.le 5))
  · have hp : (ε^50) ^ (1/10 : ℝ) = ε^5 := by
      rw [← Real.rpow_natCast,← Real.rpow_mul he.le]
      change ε ^ ((50:ℝ)*(1/10:ℝ)) = ε^5
      rw [show (50:ℝ)*(1/10:ℝ) = 5 by norm_num]
      exact Real.rpow_natCast ε 5
    have hm' : m ^ (1/10 : ℝ) ≤ H ^ (1/10 : ℝ) * ε^5 := by
      refine (Real.rpow_le_rpow hm hcap (by norm_num : (0:ℝ) ≤ 1/10)).trans_eq ?_
      rw [Real.mul_rpow hH (pow_nonneg he.le _),hp]
    calc
      _ ≤ (H ^ (1/10 : ℝ) * ε^5) * (K/ε) :=
        mul_le_mul hm' ha hA (by positivity)
      _ = (H ^ (1/10 : ℝ)*K*ε^2)*(ε*ε) := by field_simp [he.ne']; ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hε'.le (mul_nonneg he.le he.le)

/-- High orders spend one tenth of the spacing exponent, simultaneously
paying for both linear changes of units and the full embedding factor. -/
theorem high_jet_le_one {m ε A a l u v : ℝ} (hm : 0 < m) (hm₁ : m ≤ 1)
    (he : 0 < ε) (hu : 0 ≤ u) (hunits : (ε*ε)*u ≤ v)
    (hl : a+1/2+1/10 ≤ l) (hcut : Real.sqrt m * (m^a * v) ≤ A)
    (hprice : m^(1/10:ℝ)*A ≤ ε*ε) :
    m^l * u ≤ 1 := by
  apply le_of_mul_le_mul_left _ (mul_pos he he)
  calc
    _ ≤ (ε*ε) * (m^(a+1/2+1/10) * u) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hm hm₁ hl) hu)
        (mul_pos he he).le
    _ = m^(1/10:ℝ) * (Real.sqrt m * (m^a * ((ε*ε)*u))) := by
      rw [Real.rpow_add hm,Real.rpow_add hm,Real.sqrt_eq_rpow]; ring
    _ ≤ m^(1/10:ℝ) * A := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hunits (Real.rpow_nonneg hm.le _))
        (Real.sqrt_nonneg _)).trans hcut) (by positivity)
    _ ≤ _ := by simpa only [mul_one] using hprice

end MHDFourCusp.MaterialShrink
end

#print axioms MHDFourCusp.MaterialShrink.small_scales
#print axioms MHDFourCusp.MaterialShrink.high_jet_le_one
