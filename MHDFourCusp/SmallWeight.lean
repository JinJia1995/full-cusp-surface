import MHDFourCusp.PressureTopEstimate

/-!
# A coefficient estimate along one tube

The mixed estimate and the time weight only use values of the
coefficients along the solution. If all first derivatives were allowed
to have size one, the coefficient need not have size ε. We therefore
test it pointwise on the specified tube. The dependence of the order
threshold on the coefficient and compression rate is through their ratio.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event totalDiv)
open StripNorm (topWords topPower mem_topWords)

def ControlledOn (b : Box) (q : Chart) (C : ℝ) : Prop :=
  b.On fun x => ∀ {α : Word}, 2 ≤ α.length → |coefficient q α x| ≤ C * normSq q α x

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ C a t H K B ε : ℝ}
  {N : ℕ} {α : Word}

theorem Large.scale (h : Large N C c₀) (he : ε ≠ 0) :
    Large N (C*ε) (c₀*ε) := by
  refine ⟨h.1,fun α hα => ?_⟩
  rw [← mul_assoc 2, mul_div_mul_right _ _ he]
  exact h.2 α hα

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem controlled_on (g : Controlled q.e u r R D C) : ControlledOn b q C :=
  fun t ht z hz => g rfl (h.smooth t ht z hz) (h.close t ht z hz)
    (h.bounded t ht z hz) (h.derivative t ht z hz) (h.upper t ht z hz)

theorem pointwise_on (g : ControlledOn b q C) (hc : 0 ≤ C)
    (ht : t ∈ Ico b.start b.stop) (hd : HasDerivWithinAt (μ b q) a (Ici t) t)
    (hn : 2 ≤ α.length) {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    let x := event t z
    totalDiv (current q α) x ≤
      (2*(1+1/20)*count α*(-a/μ b q t) + C/μ b q t) * current q α .t x +
        remaining q α x := by
  intro x
  have hi := Ico_subset_Icc_self ht
  have hs := h.smooth t hi z hz
  have hb := g t hi z hz hn
  have hu := hs.valid.ambient
  have hv : 0 ≤ A q x (Z q α x) (Z q α x) := ConeSpeed.metric_nonneg hu _
  have hw : A q x (Z q α x) (Z q α x) ≤ normSq q α x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _)
  refine Absorption.principal (h.clock.pos t hi) (h.lower hi hz) h.rate
    (Absorption.rate h.clock ht hd) (h.narrow t hi z hz) (Nat.cast_nonneg _) hc
    hv hw (density q α x).symm.le ?_
  rw [hs.top_balance hn, Top.work, ← add_assoc]
  exact add_le_add (add_le_add le_rfl ((le_abs_self _).trans hb)) le_rfl

theorem rate_bound_on (g : ControlledOn b q C) (hc : 0 ≤ C)
    (ht : t ∈ Ico b.start b.stop) (hd : HasDerivWithinAt (μ b q) a (Ici t) t)
    (hn : 2 ≤ α.length) :
    Top.rate b q t α ≤ (2*(1+1/20)*count α*(-a/μ b q t) + C/μ b q t) *
      energy b q α t + load b q t α := by
  let κ := 2*(1+1/20)*count α*(-a/μ b q t) + C/μ b q t
  have hi := Ico_subset_Icc_self ht
  have hf := h.top_current α
  have hg := (hf.joint .t).const_mul κ
  have hh := h.remaining_joint α
  have he : b.mass (totalDiv (current q α)) t ≤
      b.mass (fun x => κ * current q α .t x + remaining q α x) t := by
    apply MeasureTheory.setIntegral_mono_on (hf.total.integrable hi)
      ((hg.add hh).integrable hi) measurableSet_Icc
    exact fun z hz => mul_le_mul_of_nonneg_left
      (h.pointwise_on g hc ht hd hn hz) (sq_nonneg _)
  rw [hg.mass_add hh hi, b.mass_const_mul] at he
  rw [Top.rate, energy, load, ← add_assoc]
  exact add_le_add he le_rfl

theorem absorption_on (g : ControlledOn b q C) (hc : 0 ≤ C)
    (hN : Large N C c₀) (ht : t ∈ Ico b.start b.stop) :
    ∃ v, HasDerivWithinAt (total b q N) v (Ici t) t ∧
      v + (2*c₀/μ b q t) * total b q N t ≤ costs b q N t := by
  have hi := Ico_subset_Icc_self ht
  obtain ⟨a,hd,ha⟩ := h.clock.falls t ht
  have hr : c₀ ≤ -a := le_neg.mpr ha
  have hp := h.clock.pos t hi
  have raw : (∑ α ∈ topWords Index N, μ b q t ^ (2 * topPower 3 N none α) * Top.rate b q t α)
      ≤ (∑ α ∈ topWords Index N,
        (2*(1+1/20)*count α*(-a/μ b q t) + C/μ b q t) *
          (μ b q t ^ (2 * topPower 3 N none α) * energy b q α t)) + costs b q N t := by
    rw [costs, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun α hα => ?_
    have hn := hN.1.trans_eq (mem_topWords.mp hα).symm
    apply (mul_le_mul_of_nonneg_left (h.rate_bound_on g hc ht hd hn)
      (h.weight_nonneg hi N α)).trans
    unfold weight
    exact le_of_eq (by ring)
  obtain ⟨v,hv,hb⟩ := Differentiation.top_estimate (topWords Index N)
    (topPower 3 N none) count (energy b q) (Top.rate b q t) hp hd
    (fun α _ => (h.top_current α).rate ht) (fun α _ => h.energy_nonneg hi α)
    h.rate hc hr raw
  refine ⟨v,hv,?_⟩
  let F := ∑ α ∈ topWords Index N,
    (topPower 3 N none α - (1 + 1/20)*count α - C/(2*c₀)) *
      (weight b q N α t * energy b q α t)
  have hF : total b q N t ≤ F := Finset.sum_le_sum fun α hα =>
    le_mul_of_one_le_left
      (mul_nonneg (h.weight_nonneg hi N α) (h.energy_nonneg hi α)) (hN.2 α hα).le
  have hE : (2*c₀/μ b q t) * total b q N t ≤ 2 * (-a/μ b q t) * F := by
    rw [mul_div_assoc]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr hp.le)
      (by norm_num)) hF (h.total_nonneg hi N)
      (mul_nonneg (by norm_num) (div_nonneg (h.rate.le.trans hr) hp.le))
  change v ≤ -2 * (-a/μ b q t) * F + costs b q N t at hb
  linarith only [hb,hE]

theorem integral_on (g : ControlledOn b q C) (hc : 0 ≤ C) (hN : Large N C c₀) :
    budget b q N c₀ ≤ total b q N b.start + ∫ t in b.start..b.stop, costs b q N t := by
  have hv := h.costs_cont N
  have hw := h.damping_cont N
  have he := integrate_right b.time (h.total_cont N) (hv.sub hw)
    (fun t ht => by
      obtain ⟨v,hv,hle⟩ := h.absorption_on g hc hN ht
      exact ⟨v,hv,le_sub_iff_add_le.mpr hle⟩)
  have hv' : ContinuousOn (costs b q N) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact hv
  have hw' : ContinuousOn (damping b q N c₀) (uIcc b.start b.stop) := by
    rw [uIcc_of_le b.time]; exact hw
  rw [intervalIntegral.integral_sub hv'.intervalIntegrable hw'.intervalIntegrable] at he
  unfold budget
  linarith only [he]

/-- A conditional comparison with the remaining integrable source.
There are no assumptions on derivatives of the energy or on the
spacing minimum. Both have already been computed from the solution. -/
theorem uniform_on (g : ControlledOn b q C) (hc : 0 ≤ C) (hN : Large N C c₀)
    (hk : 0 ≤ K) (hi : total b q N b.start ≤ B * ε^2)
    (hs : ∀ t ∈ Ico b.start b.stop, costs b q N t ≤
      K * μ b q t ^ (-(9:ℝ)/10) * (total b q N t + ε^2)) :
    budget b q N c₀ + ε^2 ≤ Real.exp (10*K/c₀) * (B+1) * ε^2 := by
  refine Dissipation.accumulate h.clock hk (h.total_cont N) (fun _ ht => h.total_nonneg ht N)
    (h.damping_cont N) (fun _ ht => h.damping_nonneg N ht) hi ?_
  intro t ht
  obtain ⟨v,hv,he⟩ := h.absorption_on g hc hN ht
  exact ⟨v,hv,he.trans (hs t ht)⟩

theorem differential_on (g : ControlledOn b q C) (hc : 0 ≤ C)
    (ge : Envelope q.e u r H) (hH : 0 < H) (hN : Large N C c₀)
    (hA : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Ico b.start b.stop) :
    ∃ v, HasDerivWithinAt (total b q N) v (Ici t) t ∧
      v + damping b q N c₀ t ≤ (2 + multiplier N c₀) * μ b q t ^ (-(4:ℝ)/5) *
        total b q N t + forcingCost b q N c₀ H R t := by
  obtain ⟨v,hv,he⟩ := h.absorption_on g hc hN ht
  exact ⟨v,hv,he.trans (h.sum_cost ge hH hA (Ico_subset_Icc_self ht))⟩

end Tube
end MHDFourCusp.MHD.PressureWord.Top
end
