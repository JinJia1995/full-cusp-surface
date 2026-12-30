import MHDFourCusp.Family
import Mathlib.Analysis.SpecialFunctions.Integrals

/-!
# Logarithmic cost on the common regular graph

Cutting off each singular kernel at the time scale ε^50 gives an
integrable coefficient, even if all four reference times coincide.
Splitting at the center gives one logarithm for each side. On a
time interval of length L/ε the two powers of ε in the logarithm
give a total of 51 per side. We also bound the exponential of the
integral by a fixed inverse power of ε.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.RegularCost
open Set Filter Topology MeasureTheory

def kernel (ε T t : ℝ) := (|T-t|+ε^50)⁻¹

def majorant (ε B : ℝ) (T : Family → ℝ) (t : ℝ) :=
  B * (ε + ∑ i, kernel ε (T i) t)

variable {ε B L H r s t C : ℝ} {T : Family → ℝ}

theorem kernel_pos (he : 0 < ε) (s t : ℝ) : 0 < kernel ε s t :=
  inv_pos.mpr (add_pos_of_nonneg_of_pos (abs_nonneg _) (pow_pos he _))

theorem kernel_continuous (he : 0 < ε) (s : ℝ) : Continuous (kernel ε s) :=
  (((continuous_const.sub continuous_id).abs).add continuous_const).inv₀
    (fun _ => (add_pos_of_nonneg_of_pos (abs_nonneg _) (pow_pos he _)).ne')

theorem majorant_continuous (he : 0 < ε) (B : ℝ) (T : Family → ℝ) :
    Continuous (majorant ε B T) :=
  continuous_const.mul (continuous_const.add
    (continuous_finset_sum _ (fun i _ => kernel_continuous he (T i))))

theorem majorant_pos (he : 0 < ε) (hb : 0 < B) (T : Family → ℝ) (t : ℝ) :
    0 < majorant ε B T t :=
  mul_pos hb (add_pos_of_pos_of_nonneg he
    (Finset.sum_nonneg (fun i _ => (kernel_pos he (T i) t).le)))

theorem majorant_base (he : 0 < ε) (hb : 0 ≤ B) (T : Family → ℝ) (t : ℝ) :
    B * ε ≤ majorant ε B T t :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (Finset.sum_nonneg (fun i _ => (kernel_pos he (T i) t).le))) hb

theorem majorant_single (he : 0 < ε) (hb : 0 ≤ B) (T : Family → ℝ) (t : ℝ) (i : Family) :
    B * kernel ε (T i) t ≤ majorant ε B T t :=
  mul_le_mul_of_nonneg_left ((Finset.single_le_sum
    (fun k _ => (kernel_pos he (T k) t).le) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left he.le)) hb

theorem kernel_cap (he : 0 < ε) (s t : ℝ) : kernel ε s t ≤ (ε^50)⁻¹ := by
  rw [kernel,← one_div,← one_div]
  exact one_div_le_one_div_of_le (pow_pos he _) (le_add_of_nonneg_left (abs_nonneg _))

/-- On the part of the chart ending at half the cutoff distance,
the kernel controls the reciprocal distance to the terminal time. -/
theorem reciprocal_le_kernel (he : 0 < ε) (ht : t ≤ s - ε^50/2) :
    (s-t)⁻¹ ≤ 3 * kernel ε s t := by
  have h₀ := pow_pos he 50
  have h : 0 < s-t := by linarith
  rw [kernel,abs_of_pos h,← div_eq_mul_inv,← one_div]
  exact (div_le_div_iff₀ h (add_pos h h₀)).mpr (by linarith)

private theorem one_side (he : 0 < ε) (hr : 0 ≤ r) :
    (∫ u in (0:ℝ)..r, (u + ε^50)⁻¹) = Real.log (r + ε^50) - Real.log (ε^50) := by
  have hh := pow_pos he 50
  have h := add_pos_of_nonneg_of_pos hr hh
  rw [intervalIntegral.integral_comp_add_right (fun u : ℝ => u⁻¹) (ε^50),zero_add,
    integral_inv_of_pos hh h,Real.log_div h.ne' hh.ne']

/-- Exact mass of one kernel, including centers at either endpoint. -/
theorem kernel_integral_eq (he : 0 < ε) (hs : 0 ≤ s) (ht : s ≤ H) :
    (∫ t in (0:ℝ)..H, kernel ε s t) =
      (Real.log (s + ε^50) - Real.log (ε^50)) +
      (Real.log (H-s + ε^50) - Real.log (ε^50)) := by
  have hi (a b : ℝ) : IntervalIntegrable (kernel ε s) volume a b :=
    (kernel_continuous he s).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s H)]
  congr 1
  · have h : (∫ t in (0:ℝ)..s, kernel ε s t) = ∫ t in (0:ℝ)..s, (s-t+ε^50)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      intro t ht'
      rw [kernel,abs_of_nonneg (sub_nonneg.mpr ht'.2)]
    rw [h,intervalIntegral.integral_comp_sub_left (fun u => (u + ε^50)⁻¹) s,
      sub_self,sub_zero,one_side he hs]
  · have h : (∫ t in s..H, kernel ε s t) = ∫ t in s..H, (t-s+ε^50)⁻¹ := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le ht]
      intro t ht'
      rw [kernel,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht'.1)]
    rw [h,intervalIntegral.integral_comp_sub_right (fun u => (u + ε^50)⁻¹) s,
      sub_self,one_side he (sub_nonneg.mpr ht)]

private theorem log_side (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 ≤ L)
    (hr : 0 ≤ r) (hm : r ≤ L/ε) :
    Real.log (r + ε^50) - Real.log (ε^50) ≤ L + 51*|Real.log ε| := by
  have hh : ε^50 ≤ 1 := pow_le_one₀ he.le hu
  have hs : r + ε^50 ≤ (L+1)/ε := by
    rw [add_div]
    exact add_le_add hm (hh.trans ((le_div_iff₀ he).mpr (by simpa using hu)))
  have h := Real.log_le_log (add_pos_of_nonneg_of_pos hr (pow_pos he _)) hs
  have hp : 0 < L+1 := by positivity
  rw [Real.log_div hp.ne' he.ne'] at h
  rw [Real.log_pow,abs_of_nonpos (Real.log_nonpos he.le hu)]
  norm_num only [Nat.cast_ofNat]
  linarith only [h,Real.log_le_sub_one_of_pos hp]

theorem kernel_integral_le (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 ≤ L)
    (hs : 0 ≤ s) (ht : s ≤ L/ε) :
    (∫ t in (0:ℝ)..L/ε, kernel ε s t) ≤ 2 * (L + 51*|Real.log ε|) := by
  rw [kernel_integral_eq he hs ht,two_mul]
  exact add_le_add (log_side he hu hl hs ht)
    (log_side he hu hl (sub_nonneg.mpr ht) (sub_le_self _ hs))

/-- The constant term contributes exactly B L. -/
theorem majorant_integral_eq (he : 0 < ε) (L B : ℝ) (T : Family → ℝ) :
    (∫ t in (0:ℝ)..L/ε, majorant ε B T t) =
      B * (L + ∑ i, ∫ t in (0:ℝ)..L/ε, kernel ε (T i) t) := by
  have hc : Continuous (fun t => ∑ i, kernel ε (T i) t) :=
    continuous_finset_sum _ (fun i _ => kernel_continuous he (T i))
  unfold majorant
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add
    ((continuous_const (y := ε)).intervalIntegrable _ _) (hc.intervalIntegrable _ _),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,div_mul_cancel₀ _ he.ne',
    intervalIntegral.integral_finset_sum
      (fun i _ => (kernel_continuous he (T i)).intervalIntegrable _ _)]

/-- A coefficient independent of the four center times. -/
def cost (L B : ℝ) := B * (L + Fintype.card Family * (2*(L+51)))

theorem cost_pos (hl : 0 < L) (hb : 0 < B) : 0 < cost L B := by
  unfold cost
  positivity

theorem majorant_integral_le (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 ≤ L) (hb : 0 ≤ B)
    (ht : ∀ i, 0 ≤ T i ∧ T i ≤ L/ε) :
    (∫ t in (0:ℝ)..L/ε, majorant ε B T t) ≤ cost L B * (1+|Real.log ε|) := by
  have h₁ : L + 51*|Real.log ε| ≤ (L+51)*(1+|Real.log ε|) := by
    linarith only [mul_nonneg hl (abs_nonneg (Real.log ε))]
  have h₂ : (∑ i, ∫ t in (0:ℝ)..L/ε, kernel ε (T i) t) ≤
      (Fintype.card Family : ℝ) * (2*(L+51)) * (1+|Real.log ε|) := by
    rw [mul_assoc,mul_assoc]
    calc
      _ ≤ ∑ _i : Family, 2*((L+51)*(1+|Real.log ε|)) :=
        Finset.sum_le_sum (fun i _ => (kernel_integral_le he hu hl (ht i).1 (ht i).2).trans
          (mul_le_mul_of_nonneg_left h₁ (by norm_num)))
      _ = _ := by simp
  rw [majorant_integral_eq he,cost,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (le_mul_of_one_le_right hl (le_add_of_nonneg_right (abs_nonneg _))) h₂) hb

/-- Every horizontal time subinterval has the same logarithmic bound. -/
theorem subinterval (he : 0 < ε) (hu : ε ≤ 1) (hl : 0 ≤ L) (hb : 0 < B)
    (ht : ∀ i, 0 ≤ T i ∧ T i ≤ L/ε)
    (ha : 0 ≤ s) (hst : s ≤ t) (hc : t ≤ L/ε) :
    (∫ u in s..t, majorant ε B T u) ≤ cost L B * (1+|Real.log ε|) := by
  refine le_trans ?_ (majorant_integral_le he hu hl hb.le ht)
  exact intervalIntegral.integral_mono_interval ha hst hc
    (Eventually.of_forall (fun u => (majorant_pos he hb T u).le))
    ((majorant_continuous he B T).intervalIntegrable _ _)

/-- The smallness threshold for the logarithmic estimate is simply 1.
There is no separation hypothesis on the center times. -/
theorem logarithmic (hl : 0 < L) (hb : 0 < B) :
    ∃ C > (0:ℝ), ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T : Family → ℝ,
      (∀ i, 0 ≤ T i ∧ T i ≤ L/ε) →
      Continuous (majorant ε B T) ∧ (∀ t, 0 < majorant ε B T t) ∧
      (∫ t in (0:ℝ)..L/ε, majorant ε B T t) ≤ C * (1+|Real.log ε|) := by
  refine ⟨cost L B,cost_pos hl hb,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)]
    with ε he hu T ht
  exact ⟨majorant_continuous he B T,majorant_pos he hb T,
    majorant_integral_le he (le_of_lt hu) hl.le hb.le ht⟩

/-- A logarithmic exponent has at most a fixed power cost. The
integer exponent can be chosen before any amplitude is specified. -/
theorem exp_le_inv_pow {n : ℕ} {u : ℝ} (he : 0 < ε)
    (hs : ε ≤ Real.exp (-1)) (hc : 0 ≤ C) (hn : 2*C ≤ n)
    (hu : u ≤ C*(1+|Real.log ε|)) : Real.exp u ≤ (ε^n)⁻¹ := by
  have hlo : Real.log ε ≤ -1 := (Real.log_le_log he hs).trans_eq (Real.log_exp _)
  have h : 1 ≤ -Real.log ε := by linarith
  rw [abs_of_nonpos (show Real.log ε ≤ 0 by linarith)] at hu
  rw [← Real.exp_log (show 0 < (ε^n)⁻¹ by positivity),Real.exp_le_exp,
    Real.log_inv,Real.log_pow]
  calc
    u ≤ C*(1 + -Real.log ε) := hu
    _ ≤ C*(-Real.log ε + -Real.log ε) :=
      mul_le_mul_of_nonneg_left (add_le_add_right h _) hc
    _ = (2*C)*(-Real.log ε) := by ring
    _ ≤ (n:ℝ)*(-Real.log ε) := mul_le_mul_of_nonneg_right hn (zero_le_one.trans h)
    _ = _ := by ring

/-- Integral bounds for comparison coefficients need no regularity of
the center times as functions of ε. The coefficient being compared
only needs to be integrable on the subinterval in question. -/
theorem gronwall (hl : 0 < L) (hb : 0 < B) :
    ∃ n : ℕ, ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ T : Family → ℝ,
      (∀ i, 0 ≤ T i ∧ T i ≤ L/ε) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ L/ε →
      ∀ f : ℝ → ℝ, IntervalIntegrable f volume s t →
      (∀ u ∈ Icc s t, f u ≤ majorant ε B T u) →
      Real.exp (∫ u in s..t, f u) ≤ (ε^n)⁻¹ := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2 * cost L B)
  refine ⟨n,?_⟩
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one),
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (Real.exp_pos (-1)))]
    with ε he hu hs T ht s t ha hst hc f hf hm
  apply exp_le_inv_pow he (le_of_lt hs) (cost_pos hl hb).le hn
  exact (intervalIntegral.integral_mono_on hst hf
    ((majorant_continuous he B T).intervalIntegrable _ _) hm).trans
    (subinterval he (le_of_lt hu) hl.le hb ht ha hst hc)

end MHDFourCusp.RegularCost
end
