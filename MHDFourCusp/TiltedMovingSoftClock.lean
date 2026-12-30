import MHDFourCusp.PressureClockIntegral

/-!
# Reducing the derivative weights while retaining the original clock

The physical spacing always has the same positive lower bound m.
For the derivative weights only, replace the base by r^(1-a) m^a,
where r is the initial minimum. No comparison of this larger base
with an actual spacing is assumed.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Set Filter Topology

variable {a b r m c x K : ℝ} {s t : ℝ} {μ : ℝ → ℝ}

def base (a r m : ℝ) := r^(1-a) * m^a

theorem base_pos (a : ℝ) (hr : 0 < r) (hm : 0 < m) : 0 < base a r m :=
  mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos hm _)

theorem entry (a : ℝ) (hr : 0 < r) : base a r r = r := by
  rw [base,← Real.rpow_add hr,sub_add_cancel,Real.rpow_one]

theorem base_at_one (r m : ℝ) : base 1 r m = m := by simp [base]

theorem lower (ha : a ≤ 1) (hm : 0 < m) (hr : m ≤ r) : m ≤ base a r m := by
  calc
    m = base a m m := (entry a hm).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hm.le hr (sub_nonneg.mpr ha))
      (Real.rpow_nonneg hm.le _)

theorem upper (ha : 0 ≤ a) (hm : 0 < m) (hr : m ≤ r) : base a r m ≤ r := by
  calc
    _ ≤ base a r r := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hm.le hr ha)
      (Real.rpow_nonneg (hm.le.trans hr) _)
    _ = _ := entry a (hm.trans_le hr)

theorem ratio (a b : ℝ) (hr : 0 < r) (hm : 0 < m) :
    base a r m / base b r m = (r/m)^(b-a) := by
  rw [base,base,mul_div_mul_comm,← Real.rpow_sub hr,← Real.rpow_sub hm,
    show 1-a-(1-b) = b-a by ring,show a-b = -(b-a) by ring,Real.rpow_neg hm.le,
    ← div_eq_mul_inv,Real.div_rpow hr.le hm.le]

theorem power_base (a x : ℝ) (hr : 0 < r) (hm : 0 < m) :
    (base a r m)^x = r^x * (r/m)^(-a*x) := by
  have eq : base a r m = r * (r/m)^(-a) := by
    have h := ratio a 0 hr hm
    simp only [base,sub_zero,Real.rpow_one,Real.rpow_zero,mul_one,zero_sub] at h
    exact (div_eq_iff hr.ne').mp h |>.trans (mul_comm _ _)
  rw [eq,Real.mul_rpow hr.le (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_mul (by positivity : 0 ≤ r/m)]

theorem base_clock (h : Time.Clock μ s t c) (ha : a ∈ Ioc 0 1) :
    Time.Clock (fun y => base a (μ s) (μ y)) s t (a*c) := by
  have hr := h.pos s (left_mem_Icc.mpr h.ordered)
  refine ⟨h.ordered,mul_pos ha.1 h.rate,?_,fun y hy => base_pos a hr (h.pos _ hy),
    (entry a hr).trans_le h.initial,?_⟩
  · exact continuousOn_const.mul
      (h.cont.rpow_const fun y hy => Or.inl (h.pos _ hy).ne')
  intro y hy
  obtain ⟨d,der,fall⟩ := h.falls _ hy
  have my := h.pos y (Ico_subset_Icc_self hy)
  refine ⟨_,(der.rpow_const (Or.inl my.ne') (p := a)).const_mul ((μ s)^(1-a)),?_⟩
  have r : 1 ≤ base a (μ s) (μ y) / μ y :=
    (one_le_div my).mpr (lower ha.2 my (Closing.fall h (Ico_subset_Icc_self hy)))
  rw [Real.rpow_sub_one my.ne']
  calc
    _ = (base a (μ s) (μ y) / μ y) * (d*a) := by unfold base; ring
    _ ≤ d*a := by
      have h0 : d*a ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (fall.trans (neg_nonpos.mpr h.rate.le)) ha.1.le
      exact (mul_le_mul_of_nonpos_right r h0).trans_eq (one_mul _)
    _ ≤ -c*a := mul_le_mul_of_nonneg_right fall ha.1.le
    _ = _ := by ring

/-- One rate for the square of an old lower energy, including up to
two removals of √J. The number r is the same at all orders. -/
def rate (a r m : ℝ) := r^(-(9:ℝ)/10) * (r/m)^(1-a/20)

theorem rate_pos (a : ℝ) (hr : 0 < r) (hm : 0 < m) : 0 < rate a r m := by
  unfold rate
  positivity

theorem transfer (ha : a ∈ Ioc 0 1) (hm : 0 < m) (hr : m ≤ r) (hr₁ : r ≤ 1)
    (hx : x ≤ 9/10) (step : (b-a)*K ≤ a/20) :
    (base a r m)^(-x) * (base a r m / m) * (base a r m / base b r m)^K ≤
      rate a r m := by
  have h₀ := hm.trans_le hr
  have q : 1 ≤ r/m := (one_le_div hm).mpr hr
  have pq : 0 < r/m := zero_lt_one.trans_le q
  have change : base a r m / m = (r/m)^(1-a) := by
    simpa only [base_at_one] using ratio a 1 h₀ hm
  rw [change,ratio a b h₀ hm,power_base _ _ h₀ hm,
    ← Real.rpow_mul pq.le, mul_assoc, mul_assoc,
    ← Real.rpow_add pq,← Real.rpow_add pq]
  unfold rate
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge h₀ hr₁ (by linarith only [hx]))
    (Real.rpow_le_rpow_of_exponent_le q ?_) (Real.rpow_nonneg pq.le _) (Real.rpow_nonneg h₀.le _)
  linarith only [step,mul_le_mul_of_nonneg_left hx ha.1.le]

theorem rate_eq (a : ℝ) (hr : 0 < r) (hm : 0 < m) :
    rate a r m = r^((1:ℝ)/10-a/20) * m^(-(1-a/20)) := by
  unfold rate
  rw [Real.div_rpow hr.le hm.le,← mul_div_assoc,← Real.rpow_add hr,
    show -(9:ℝ)/10+(1-a/20) = 1/10-a/20 by ring,Real.rpow_neg hm.le,div_eq_mul_inv]

#print axioms base_clock
#print axioms transfer
#print axioms rate_eq
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

