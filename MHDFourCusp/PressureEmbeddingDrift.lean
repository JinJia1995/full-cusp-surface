import MHDFourCusp.PressureEmbeddingSup
import MHDFourCusp.PressureGain
import TimePoint

/-!
# Time increments of the actual pressure jets

The time derivative is prepended to the mixed word by commutation.
The comparison uses the spatial minimum itself, including times
at which it is attained at more than one point.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube μ)
open Hierarchy (direct sliceSup)
open scoped ContDiff

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {s t A M C L H c ε : ℝ} {N : ℕ} {β : Word} {z : Space}

def path (q : Chart) (β : Word) (z : Space) (t : ℝ) :=
  jet β (state q) (event t z)

theorem path_deriv (h : Smooth q (event t z)) (β : Word) :
    HasDerivAt (path q β z) (jet (none :: β) (state q) (event t z)) t := by
  have hd : HasDerivAt (fun s => event s z) (PressureEnergy.vec .t) t := by
    simpa only [one_smul] using
      ((hasDerivAt_id' t).smul_const (PressureEnergy.vec .t)).add_const (Cartesian.spatial 2 z)
  rw [jet_cons,commute h.packed]
  exact ((jet_smooth h.packed β).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hd

theorem path_cont (h : Tube b q cut u r R D c₀) (β : Word) (hz : z ∈ Icc b.lo b.hi) :
    ContinuousOn (path q β z) (Icc b.start b.stop) :=
  fun s hs => (path_deriv (h.smooth s hs z hz) β).continuousAt.continuousWithinAt

/-- The scaled direct-energy trial bound costs a single inverse
amplitude after embedding. -/
theorem factor_scaled_direct (he : 0 < ε) (hu : ε ≤ 1) (hC : 0 ≤ C)
    (hM : 0 ≤ M) :
    factor b C A (M/ε^2) ≤ factor b C A M / ε := by
  let V := volume.real (Icc b.lo b.hi) * A^2
  have hV : 0 ≤ V := by
    unfold V
    positivity
  have he₂ : 0 < ε^2 := pow_pos he 2
  have hV' : V ≤ V / ε^2 := (le_div_iff₀ he₂).mpr
    (mul_le_of_le_one_right hV (pow_le_one₀ he.le hu))
  have hb : V + M / ε^2 ≤ (V + M) / ε^2 := by
    rw [add_div]
    exact add_le_add_right hV' _
  have hh := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) hC
  unfold factor budget
  rw [Real.sqrt_div (add_nonneg hV hM), Real.sqrt_sq he.le, ← mul_div_assoc] at hh
  exact hh

namespace Embeds

theorem slice_trial {P K S : ℝ} (e : Embeds b C) (h : Tube b q cut u r R D c₀)
    (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hu : ε ≤ 1)
    (hscale : ShortStrip.Scale (μ b q) b.start c₀ P c ε)
    (hmin : μ b q t ≤ μ b q b.start) (hm : ε^2 * direct b q N t ≤ K)
    (hl : Low b q L t) (hs : 1 ≤ S) (hL : L ≤ S)
    (hS : factor b C A K * P ^ ((1:ℝ)/10) ≤ S) :
    sliceSup b q N S t := by
  have he := hscale.pos
  have hm' : direct b q N t ≤ K/ε^2 :=
    (le_div_iff₀ (pow_pos he 2)).mpr (by rwa [mul_comm])
  have hp : 0 ≤ (μ b q t) ^ ((1:ℝ)/10) :=
    Real.rpow_nonneg (h.clock.pos t ht).le _
  have hf := factor_scaled_direct (b := b) (A := A) he hu hC hK
  apply e.slice_of_short h ht hc hm' hl hs hL
  calc
    factor b C A (K/ε^2) * μ b q t ^ ((1:ℝ)/10) ≤
        (factor b C A K / ε) * μ b q t ^ ((1:ℝ)/10) :=
      mul_le_mul_of_nonneg_right hf hp
    _ ≤ (factor b C A K / ε) * (P ^ ((1:ℝ)/10) * ε) :=
      mul_le_mul_of_nonneg_left (ShortStrip.reserve_tenth hscale (h.clock.pos t ht).le hmin hu)
        (div_nonneg (factor_nonneg b hC A K) he.le)
    _ = factor b C A K * P ^ ((1:ℝ)/10) := by field_simp [he.ne'] <;> ring
    _ ≤ S := hS

end Embeds

namespace Embeds
variable (e : Embeds b C) (hC : 0 ≤ C) (h : Tube b q cut u r R D c₀)
  (hn : 16 ≤ N) (hc : ∀ y ∈ Icc b.start t, Collar b q N A y)
  (hm : ∀ y ∈ Icc b.start t, direct b q N y ≤ M)

include e h hn hc hm

theorem path_bound (ht : t ∈ Icc b.start b.stop) (hb : β.length ≤ 13)
    (hz : z ∈ Icc b.lo b.hi) :
    ∀ y ∈ Ico b.start t, ∃ v, HasDerivWithinAt (path q β z) v (Ici y) y ∧
      ‖v‖ ≤ factor b C A M * μ b q y ^ (-(1:ℝ)/2) := by
  intro y hy
  have hy' := Ico_subset_Icc_self hy
  have hi : y ∈ Icc b.start b.stop := ⟨hy.1,hy.2.le.trans ht.2⟩
  exact ⟨_,(path_deriv (h.smooth y hi z hz) β).hasDerivWithinAt,
    e.low_time h hi (hc y hy') (hm y hy') hn hb hz⟩

include hC

theorem increment (ht : t ∈ Icc b.start b.stop) (hs : s ∈ Icc b.start t)
    (hb : β.length ≤ 13) (hz : z ∈ Icc b.lo b.hi) :
    ‖path q β z t - path q β z s‖ ≤
      (2 * factor b C A M / c₀) * (Real.sqrt (μ b q s) - Real.sqrt (μ b q t)) :=
  (ShortStrip.restrict h.clock ht).point (factor_nonneg b hC A M)
    ((path_cont h β hz).mono (Icc_subset_Icc_right ht.2))
    (e.path_bound h hn hc hm ht hb hz) hs.1 hs.2 le_rfl

theorem drift (ht : t ∈ Icc b.start b.stop)
    (hscale : ShortStrip.Scale (μ b q) b.start c₀ H c ε)
    (hb : β.length ≤ 13) (hz : z ∈ Icc b.lo b.hi) :
    ‖path q β z t - path q β z b.start‖ ≤ ShortStrip.low H c (factor b C A M) ε := by
  have he := e.increment hC h hn hc hm ht (left_mem_Icc.mpr ht.1) hb hz
  have hp := factor_nonneg b hC A M
  have hh := ShortStrip.low_bound hscale (h.clock.pos _ (left_mem_Icc.mpr b.time)).le hp
  refine he.trans ((mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg zero_le_two hp) h.rate.le)).trans (le_trans (le_of_eq ?_) hh))
  rw [Time.potential,show (1:ℝ)-1/2 = 1/2 by norm_num, ← Real.sqrt_eq_rpow]
  ring

theorem propagate (ht : t ∈ Icc b.start b.stop)
    (hscale : ShortStrip.Scale (μ b q) b.start c₀ H c ε)
    (hl : Low b q L b.start) :
    Low b q (L + ShortStrip.low H c (factor b C A M) ε) t := by
  intro β hp hb z hz
  have hi : ‖path q β z b.start‖ ≤ L := hl β hp hb z hz
  have hv := e.drift hC h hn hc hm ht hscale hb hz
  change ‖path q β z t‖ ≤ _
  rw [← add_sub_cancel (path q β z b.start) (path q β z t)]
  exact (norm_add_le _ _).trans (add_le_add hi hv)

end Embeds
end MHDFourCusp.MHD.PressureWord.Sobolev
end
