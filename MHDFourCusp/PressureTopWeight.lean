import MHDFourCusp.PressureMinimum

/-!
# Absorption of the singular top-order terms

The time exponent is 9N/10 + 3p/10 - 6s₀/5 at large N.
Differentiate the weight from the right, allowing any ties among
the minimizers of J. Its derivative absorbs the p-fold time term
and the order-independent linear term in the original MHD norm.
The estimate leaves only the three explicit remaining pairings
and the collar flux.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event totalDiv)
open StripNorm (topWords topPower mem_topWords)

namespace Top
def energy (b : Box) (q : Chart) (α : Word) := b.mass (current q α .t)

def rate (b : Box) (q : Chart) (t : ℝ) (α : Word) :=
  b.mass (totalDiv (current q α)) t + b.collar (current q α) t

def load (b : Box) (q : Chart) (t : ℝ) (α : Word) :=
  b.mass (remaining q α) t + b.collar (current q α) t

def count (α : Word) : ℝ := α.count none

theorem count_eq (α : Word) : StripNorm.timeCount (none : Index) α = count α := by
  induction α with
  | nil => rfl
  | cons i α ih =>
    simp only [StripNorm.timeCount,count,List.count_cons,Nat.cast_add,beq_iff_eq] at ih ⊢
    rw [ih]

theorem power_eq (N : ℕ) (α : Word) :
    topPower 3 N none α = Weights.b (Weights.s₀ 3) N (count α) := by
  rw [topPower, count_eq]
  rfl

def weight (b : Box) (q : Chart) (N : ℕ) (α : Word) (t : ℝ) :=
  μ b q t ^ (2 * topPower 3 N none α)

def total (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  ∑ α ∈ topWords Index N, weight b q N α t * energy b q α t

def costs (b : Box) (q : Chart) (N : ℕ) (t : ℝ) :=
  ∑ α ∈ topWords Index N, weight b q N α t * load b q t α

/-- Only low norms of the actual chart enter the compression test. -/
structure Tube (b : Box) (q : Chart) (cut : ℝ → ℝ) (u : State)
    (r R D c₀ : ℝ) : Prop extends Strip b q cut where
  rate : 0 < c₀
  close : b.On (fun x => dist (q.args x) (u,0) ≤ r)
  bounded : b.On (fun x => ‖state q x‖ ≤ R)
  derivative : b.On (fun x => ∀ j, ‖gradient (state q) x j‖ ≤ D)
  upper : b.On (fun x => q.J x ≤ 1)
  falls : b.On (fun x => c₀ ≤ -dJ q x .t)
  narrow : b.On (fun x => -dJ q x .t ≤ (1+1/20)*c₀)

/-- A single order threshold applies at every point of every strip
in the prescribed range. -/
def Large (N : ℕ) (C c₀ : ℝ) : Prop :=
  2 ≤ N ∧ ∀ α ∈ topWords Index N, 1 <
    topPower 3 N none α - (1+1/20) * count α - C / (2 * c₀)

theorem threshold (C c₀ : ℝ) : ∃ n : ℕ, ∀ N ≥ n, Large N C c₀ := by
  obtain ⟨m,hm⟩ := Weights.choose_order 3 (C / (2 * c₀))
  refine ⟨max 2 m,fun N hN => ⟨(le_max_left _ _).trans hN,?_⟩⟩
  intro α hα
  have hc : α.count none ≤ N := List.count_le_length.trans_eq (mem_topWords.mp hα)
  rw [power_eq]
  exact (hm N ((le_max_right _ _).trans hN)).2 (count α) (by unfold count; exact_mod_cast hc)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ C a t : ℝ}
  {N : ℕ} {α : Word}

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem clock : Time.Clock (μ b q) b.start b.stop c₀ :=
  h.toStrip.clock h.rate h.upper h.falls

theorem weight_cont (N : ℕ) (α : Word) :
    ContinuousOn (weight b q N α) (Icc b.start b.stop) :=
  h.clock.cont.rpow_const fun t ht => Or.inl (h.clock.pos t ht).ne'

theorem total_cont (N : ℕ) : ContinuousOn (total b q N) (Icc b.start b.stop) :=
  continuousOn_finset_sum (f := fun α t => weight b q N α t * energy b q α t) _
    fun α _ => (h.weight_cont N α).mul ((h.top_current α).joint .t).mass_cont

theorem costs_cont (N : ℕ) : ContinuousOn (costs b q N) (Icc b.start b.stop) :=
  continuousOn_finset_sum (f := fun α t => weight b q N α t * load b q t α) _
    fun α _ => (h.weight_cont N α).mul
      ((h.remaining_joint α).mass_cont.add (h.top_current α).collar_cont)

theorem energy_nonneg (ht : t ∈ Icc b.start b.stop) (α : Word) : 0 ≤ energy b q α t :=
  PressureEnergy.Box.mass_nonneg
    (fun t ht z hz => (h.smooth t ht z hz).density_nonneg α) ht

theorem weight_nonneg (ht : t ∈ Icc b.start b.stop) (N : ℕ) (α : Word) :
    0 ≤ weight b q N α t := Real.rpow_nonneg (h.clock.pos t ht).le _

theorem total_nonneg (ht : t ∈ Icc b.start b.stop) (N : ℕ) : 0 ≤ total b q N t :=
  Finset.sum_nonneg fun α _ => mul_nonneg (h.weight_nonneg ht N α) (h.energy_nonneg ht α)

theorem pointwise (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
    (ht : t ∈ Ico b.start b.stop) (hd : HasDerivWithinAt (μ b q) a (Ici t) t)
    (hn : 2 ≤ α.length) {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    let x := event t z
    totalDiv (current q α) x ≤
      (2*(1+1/20)*count α*(-a/μ b q t) + C/μ b q t) * current q α .t x +
        remaining q α x := by
  intro x
  have hi := Ico_subset_Icc_self ht
  have hs := h.smooth t hi z hz
  have hb := g rfl hs (h.close t hi z hz) (h.bounded t hi z hz)
    (h.derivative t hi z hz) (h.upper t hi z hz) hn
  have hu := hs.valid.ambient
  have hv : 0 ≤ A q x (Z q α x) (Z q α x) := ConeSpeed.metric_nonneg hu _
  have hw : A q x (Z q α x) (Z q α x) ≤ normSq q α x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => ConeSpeed.metric_nonneg hu _)
  refine Absorption.principal (h.clock.pos t hi) (h.lower hi hz) h.rate
    (Absorption.rate h.clock ht hd) (h.narrow t hi z hz) (Nat.cast_nonneg _) hc
    hv hw (density q α x).symm.le ?_
  rw [hs.top_balance hn, Top.work, ← add_assoc]
  exact add_le_add (add_le_add le_rfl ((le_abs_self _).trans hb)) le_rfl

theorem rate_bound (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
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
      (h.pointwise g hc ht hd hn hz) (sq_nonneg _)
  rw [hg.mass_add hh hi, b.mass_const_mul] at he
  rw [Top.rate, energy, load, ← add_assoc]
  exact add_le_add he le_rfl


theorem absorption (g : Controlled q.e u r R D C) (hc : 0 ≤ C)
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
    apply (mul_le_mul_of_nonneg_left (h.rate_bound g hc ht hd hn)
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

end Tube
end Top
end MHDFourCusp.MHD.PressureWord
end
