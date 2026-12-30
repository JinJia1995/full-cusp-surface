import MHDFourCusp.PressureEmbeddingSpatial

/-!
# Removing the cell weight and the spacing

Use the energy where χ² is at least one. On its complement assume the
ordinary bounds on the regular collar. The embedding uses the full
cell and thus never differentiates χ, J or the minimum of J.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Sobolev
open Cusp Set MeasureTheory
open PressureRows (Chart)
open PressureEnergy (Box Space event)
open Top (Tube μ)
open StripNorm (lowPower)
open Hierarchy (raw w direct positive)
open scoped ContDiff

def Collar (b : Box) (q : Chart) (N : ℕ) (A t : ℝ) : Prop :=
  ∀ β ∈ positive N, ∀ z ∈ Icc b.lo b.hi, b.weight z < 1 →
    ‖jet β (state q) (event t z)‖ ≤ A

def budget (b : Box) (A M : ℝ) :=
  volume.real (Icc b.lo b.hi) * A^2 + M

variable {b : Box} {q : Chart} {cut : ℝ → ℝ} {u : State} {r R D c₀ : ℝ}
  {t m J A M s : ℝ} {N : ℕ} {α β : Word}

theorem price (hα : α.length ≤ 2) (ht : none ∉ α) (β : Word) :
    lowPower 3 none (β ++ α) + 1/2 ≤ Products.loss β := by
  rw [lowPower,Top.count_eq,Top.count,List.count_append,List.count_eq_zero_of_not_mem ht,
    Nat.add_zero (β.count none),List.length_append,Nat.cast_add,Products.loss]
  have hh : (α.length:ℝ) ≤ Weights.sob 3 := by
    exact_mod_cast (show α.length ≤ Weights.sob 3 from hα)
  exact add_le_add_right (Weights.b_mono _ (add_le_add_left hh _) le_rfl) _

theorem exponent {p : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (hj : m ≤ J)
    (hp : p + 1/2 ≤ s) :
    m ^ (2*s) ≤ m ^ (2*p) * J := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hj (Real.rpow_pos_of_pos hm _).le)
  conv_rhs => rhs;rw [← Real.rpow_one m]
  rw [← Real.rpow_add hm]
  exact Real.rpow_le_rpow_of_exponent_ge hm hm' (by linarith)

theorem restore {w p a v : ℝ} (hm : 0 < m) (hm' : m ≤ 1) (hj : m ≤ J)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hs : p + 1/2 ≤ s)
    (ha : 0 ≤ a) (hv : J * a^2 ≤ v) (hc : w < 1 → a ≤ A) :
    m ^ (2*s) * a^2 ≤ A^2 + m ^ (2*p) * (w * v) := by
  have hJ := hm.le.trans hj
  have hv' := (mul_nonneg hJ (sq_nonneg _)).trans hv
  have hpow := (Real.rpow_pos_of_pos hm (2*p)).le
  rcases lt_or_ge w 1 with h | h
  · have hu := Real.rpow_le_one hm.le hm' (show (0:ℝ) ≤ 2*s by linarith)
    exact ((mul_le_of_le_one_left (sq_nonneg _) hu).trans
      (pow_le_pow_left₀ ha (hc h) 2)).trans
        (le_add_of_nonneg_right (mul_nonneg hpow (mul_nonneg hw hv')))
  refine le_add_of_nonneg_of_le (sq_nonneg A) ?_
  refine (mul_le_mul_of_nonneg_right (exponent hm hm' hj hs) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.trans (le_mul_of_one_le_left hv' h)) hpow

theorem loss_half (β : Word) (hn : β.length ≤ 14) : Products.loss β = 1/2 := by
  have ht : (β.count none:ℝ) ≤ β.length := by
    exact_mod_cast List.count_le_length (a := none) (l := β)
  have hn' : (β.length:ℝ) ≤ 14 := by exact_mod_cast hn
  norm_num [Products.loss,Weights.sob,Weights.s₀,Weights.b,Weights.degree]
  linarith

variable (h : Tube b q cut u r R D c₀)
include h

theorem direct_nonneg (ht : t ∈ Icc b.start b.stop) (N : ℕ) : 0 ≤ direct b q N t :=
  Finset.sum_nonneg (fun β _ =>
    mul_nonneg (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le
      (Box.mass_nonneg (fun y hy z hz => Hierarchy.raw_pos (h.smooth y hy z hz) N β) ht))

theorem weighted (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hb : β ∈ positive N) (hs : lowPower 3 none β + 1/2 ≤ s) :
    μ b q t ^ (2*s) * integral b (jet β (state q)) t ≤ budget b A (direct b q N t) := by
  have hf := square_integrable (fun z hz => jet_smooth (h.smooth t ht z hz).packed β)
  have hi : IntegrableOn (fun _ : Space => A^2) (Icc b.lo b.hi) :=
    continuousOn_const.integrableOn_Icc
  have hg := (Hierarchy.raw_joint h N β).integrable ht
  have hh := setIntegral_mono_on (hf.const_mul (μ b q t ^ (2*s)))
    (hi.add (hg.const_mul (w b q β t))) measurableSet_Icc
    (fun z hz => restore (h.clock.pos t ht) (h.mu_le_one ht) (h.toStrip.lower ht hz)
      (show 0 ≤ b.weight z from sq_nonneg _) (Weights.b_nonneg _ _ _) hs (norm_nonneg _)
      (Hierarchy.raw_controls (h.smooth t ht z hz) (h.upper t ht z hz) N β) (hc β hb z hz))
  rw [integral_const_mul,integral_add' hi (hg.const_mul _),integral_const_mul,setIntegral_const,
    smul_eq_mul] at hh
  exact hh.trans (add_le_add le_rfl (Hierarchy.term_le h ht hb))

theorem spatial_bound (ht : t ∈ Icc b.start b.stop) (hc : Collar b q N A t)
    (hm : direct b q N t ≤ M) (hb : 0 < β.length) (hn : β.length + 2 ≤ N)
    (hα : α.length ≤ 2) (ha : none ∉ α) :
    integral b (jet (β ++ α) (state q)) t ≤
      (μ b q t ^ (-Products.loss β))^2 * budget b A M := by
  have hp := h.clock.pos t ht
  have hg : β ++ α ∈ positive N := by
    rw [Hierarchy.mem_positive (by omega : 0 < N),List.length_append]
    omega
  have hw := weighted h ht hc hg (price hα ha β)
  have hu := hw.trans (show budget b A (direct b q N t) ≤ budget b A M from
    add_le_add le_rfl hm)
  rw [← Real.rpow_mul_natCast hp.le, Nat.cast_ofNat,neg_mul,mul_comm (Products.loss β),
    Real.rpow_neg hp.le]
  exact (le_inv_mul_iff₀ (Real.rpow_pos_of_pos hp _)).mpr hu

end MHDFourCusp.MHD.PressureWord.Sobolev
end
