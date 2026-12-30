import MHDFourCusp.SmallWeightHigh

/-!
# Integrated estimates with the local coefficient bound

The top estimate uses the power 4/5. For the full hierarchy we use 9/10
and retain the sign of the remainder. One integrating factor argument
works for both powers. It also permits a smaller factor at the initial
time when the entrance spacing is small.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box)
open PressureEnergy.Solution (Bounds)
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H C t : ℝ}
  {ν δ c L : ℝ} {N : ℕ}

namespace Top

/-- The source can change sign. The factor multiplying the initial
energy is its actual entrance value. -/
theorem integrate_factor {m E W f : ℝ → ℝ} {a b K c s : ℝ}
    (w : Time.Clock m a b c) (hk : 0 ≤ K) (hs : s < 1)
    (ce : ContinuousOn E (Icc a b)) (cw : ContinuousOn W (Icc a b))
    (cf : ContinuousOn f (Icc a b))
    (he : ∀ t ∈ Icc a b, 0 ≤ E t) (hw : ∀ t ∈ Icc a b, 0 ≤ W t)
    (hd : ∀ t ∈ Ico a b, ∃ v, HasDerivWithinAt E v (Ici t) t ∧
      v + W t ≤ K * m t ^ (-s) * E t + f t) :
    E b + (∫ t in a..b, W t) ≤ Real.exp (Time.potential s K c (m a)) * E a +
      ∫ t in a..b, Real.exp (Time.potential s K c (m t)) * f t := by
  let P := fun t => Time.potential s K c (m t)
  have hP (t) (ht : t ∈ Icc a b) : 1 ≤ Real.exp (P t) :=
    Real.one_le_exp (mul_nonneg (div_nonneg hk (mul_nonneg w.rate.le (sub_nonneg.mpr hs.le)))
      (Real.rpow_nonneg (w.pos t ht).le _))
  have cp : ContinuousOn P (Icc a b) := w.continuousPotential hs K
  have cg := cp.rexp.mul cf
  have hle : Real.exp (P b) * E b ≤ Real.exp (P a) * E a +
      ∫ t in a..b, Real.exp (P t) * f t - W t := by
    apply integrate_right w.ordered (cp.rexp.mul ce) (cg.sub cw)
    intro t ht
    have hi := Ico_subset_Icc_self ht
    obtain ⟨v,hv,hv'⟩ := hd t ht
    obtain ⟨p,hp,hp'⟩ := w.potentialRate hs hk t ht
    refine ⟨_,hp.exp.mul hv,?_⟩
    change Real.exp (P t) * p * E t + Real.exp (P t) * v ≤ _
    have h₁ := mul_le_mul_of_nonneg_left hv' (Real.exp_pos (P t)).le
    have h₂ := mul_le_mul_of_nonneg_right hp' (mul_nonneg (Real.exp_pos (P t)).le (he t hi))
    have h₃ := le_mul_of_one_le_left (hw t hi) (hP t hi)
    linarith only [h₁,h₂,h₃]
  rw [← uIcc_of_le w.ordered] at cg cw
  rw [intervalIntegral.integral_sub cg.intervalIntegrable cw.intervalIntegrable] at hle
  have ht := right_mem_Icc.mpr w.ordered
  exact (le_sub_iff_add_le.mp ((le_mul_of_one_le_left (he b ht) (hP b ht)).trans
    (hle.trans_eq (add_sub_assoc _ _ _).symm)))

theorem factor_le {m K c s : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 1)
    (hk : 0 ≤ K) (hc : 0 < c) (hs : s < 1) :
    Real.exp (Time.potential s K c m) ≤ Real.exp (K / (c * (1 - s))) :=
  Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (div_nonneg hk (mul_nonneg hc.le (sub_nonneg.mpr hs.le)))
    (Real.rpow_le_one hm hm' (sub_nonneg.mpr hs.le)))

theorem Tube.squares_on (h : Tube b q cut u r R D c₀) (g : ControlledOn b q C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    budget b q N c₀ ≤
      Real.exp (5*(2+multiplier N c₀)/c₀) * initialCost b q N c₀ H R := by
  let K := 2 + multiplier N c₀
  let P := fun t => Time.potential ((4:ℝ)/5) K c₀ (μ b q t)
  have hs : (4:ℝ)/5 < 1 := by norm_num
  have hk : 0 ≤ K := add_nonneg (by norm_num) (h.multiplier_nonneg N)
  have hf := h.forcing_cont N H
  have hw := integrate_factor h.clock hk hs (h.total_cont N) (h.damping_cont N) hf
    (fun _ ht => h.total_nonneg ht N) (fun _ ht => h.damping_nonneg N ht)
    (fun _ ht => by
      rw [← neg_div]
      exact h.differential_on g hc ge hH hN hA ht)
  have hp (t : ℝ) (ht : t ∈ Icc b.start b.stop) : Real.exp (P t) ≤ Real.exp (5*K/c₀) := by
    have hl := factor_le (h.clock.pos t ht).le (h.mu_le_one ht) hk h.rate hs
    rwa [show K / (c₀ * (1 - (4:ℝ)/5)) = 5*K/c₀ by ring] at hl
  refine hw.trans ?_
  unfold initialCost
  rw [mul_add, ← intervalIntegral.integral_const_mul]
  have hi := left_mem_Icc.mpr b.time
  have cp : ContinuousOn P (Icc b.start b.stop) := h.clock.continuousPotential hs K
  have cg := cp.rexp.mul hf
  have cj := (continuousOn_const (c := Real.exp (5*K/c₀))).mul hf
  rw [← uIcc_of_le b.time] at cg cj
  exact add_le_add (mul_le_mul_of_nonneg_right (hp b.start hi) (h.total_nonneg hi N))
    (intervalIntegral.integral_mono_on b.time cg.intervalIntegrable cj.intervalIntegrable
      (fun t ht => mul_le_mul_of_nonneg_right (hp t ht) (h.forcing_nonneg N hH.le ht)))

end Top

namespace Hierarchy

theorem signed_on (h : Tube b q cut u r R D c₀) (a : Bounds b q cut ν δ c L)
    (g : Top.ControlledOn b q C) (hc : 0 ≤ C)
    (ge : Top.Envelope q.e u r H) (hH : 0 < H) (hN : Top.Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3) :
    budget b q cut ν c c₀ N ≤ signedCost b q cut ν L c₀ H R N := by
  let K := rate N c₀ L
  have hs : (9:ℝ)/10 < 1 := by norm_num
  have hk := rate_pos h a N
  have hw := Top.integrate_factor h.clock hk hs (energy_cont h ν N) (damping_cont h ν c N)
    (remainder_cont h ν H N) (fun _ ht => (nonneg h a N ht).1) (fun _ ht => (nonneg h a N ht).2)
    (fun _ ht => by
      rw [← neg_div]
      exact reduced_on h a g hc ge hH hN hA ht)
  have hi := left_mem_Icc.mpr b.time
  have hl := Top.factor_le (h.clock.pos _ hi).le (h.mu_le_one hi) hk h.rate hs
  rw [show K / (c₀ * (1 - (9:ℝ)/10)) = 10*K/c₀ by ring] at hl
  exact hw.trans (add_le_add (mul_le_mul_of_nonneg_right hl (nonneg h a N hi).1) le_rfl)

end Hierarchy
end MHDFourCusp.MHD.PressureWord
end
