import MHDFourCusp.PressureMixed

/-!
# Squaring the fine and rough commutators

The fine terms have no J in front of their pairing. The rough terms
carry J. The distinction produces the powers 3/5 and 8/5 in the
squared spatial estimates after taking out μ^(-4/5).
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology Set
open PressureRows (Chart)
open PressureEnergy (Box event)
open scoped ContDiff

def F (q : Chart) (α : Word) (x : Point) := pieces (fine (remainder q α x))

def FZ (q : Chart) (α : Word) (x : Point) := Coupling.imageZ (c q x) (F q α x)

def FB (q : Chart) (α : Word) (i : Fin 2) (x : Point) :=
  Coupling.imageB (c q x) (F q α x) i

def RB (q : Chart) (α : Word) (i : Fin 2) (x : Point) :=
  (c q x).ehat (source q α x) i

def RZ (q : Chart) (α : Word) (x : Point) :=
  ∑ i, (c q x).C i (RB q α i x)

def fineSq (q : Chart) (α : Word) (x : Point) :=
  Coupling.square (A q x) (FZ q α x) (fun i => FB q α i x)

def roughSq (q : Chart) (α : Word) (x : Point) :=
  q.J x * Coupling.square (A q x) (RZ q α x) (fun i => RB q α i x)

variable {q : Chart} {x : Point} {α : Word} {m : ℝ}

private theorem test_le (h : Smooth q x) (α : Word) {a : ℝ} (ha : 0 < a)
    (z : State) (f : Fin 2 → State) :
    Coupling.test (A q x) (c q x) (field q α x) z f ≤
      a * normSq q α x + Coupling.square (A q x) z f / a := by
  have ht (u v) : 2 * A q x u v ≤ a * A q x u u + A q x v v / a :=
    (le_abs_self _).trans (Coupling.form_young (A q x) (metric_comm _)
      (ConeSpeed.metric_nonneg h.valid.ambient) u v ha)
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => ht (B q α i x) (f i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum _ _ a, ← Finset.sum_div] at hb
  refine (add_le_add (ht (Z q α x) z) hb).trans_eq ?_
  rw [normSq, Coupling.square, add_div, mul_add]
  ring

theorem fine_estimate (h : Smooth q x) (hm : 0 < m) (hj : m ≤ q.J x) (α : Word) :
    fineWork q α x ≤ m ^ (-(4:ℝ)/5) *
      (current q α .t x + m ^ ((3:ℝ)/5) * fineSq q α x) := by
  have hw : m ^ ((1:ℝ)/5) = m ^ (-(4:ℝ)/5) * m := by
    conv_rhs => rhs; rw [← Real.rpow_one m]
    rw [← Real.rpow_add hm]
    norm_num
  have hp : (m ^ ((1:ℝ)/5))⁻¹ = m ^ (-(4:ℝ)/5) * m ^ ((3:ℝ)/5) := by
    rw [← Real.rpow_neg hm.le, ← Real.rpow_add hm]
    norm_num
  have hs := test_le h α (Real.rpow_pos_of_pos hm ((1:ℝ)/5))
    (FZ q α x) (fun i => FB q α i x)
  apply hs.trans
  rw [div_eq_mul_inv _ (m ^ ((1:ℝ)/5)), hp, hw, density, mul_add, mul_assoc]
  refine add_le_add ?_ (le_of_eq ?_)
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hj (h.norm_nonneg α))
      (Real.rpow_pos_of_pos hm _).le
  · unfold fineSq
    ring

theorem rough_estimate (h : Smooth q x) (hm : 0 < m) (α : Word) :
    roughWork q α x ≤ m ^ (-(4:ℝ)/5) *
      (current q α .t x + m ^ ((8:ℝ)/5) * roughSq q α x) := by
  have he : roughWork q α x =
      q.J x * Coupling.test (A q x) (c q x) (field q α x)
        (RZ q α x) (fun i => RB q α i x) := by
    change Coupling.test (A q x) (c q x) (field q α x)
      (q.J x • RZ q α x) (fun i => q.J x • RB q α i x) = _
    simp only [Coupling.test,map_smul,smul_eq_mul,mul_left_comm (2:ℝ) (q.J x),
      ← Finset.mul_sum,mul_add]
  have hp : (m ^ (-(4:ℝ)/5))⁻¹ = m ^ (-(4:ℝ)/5) * m ^ ((8:ℝ)/5) := by
    rw [← Real.rpow_neg hm.le, ← Real.rpow_add hm]
    norm_num
  have hs := test_le h α (Real.rpow_pos_of_pos hm (-(4:ℝ)/5))
    (RZ q α x) (fun i => RB q α i x)
  rw [he]
  apply (mul_le_mul_of_nonneg_left hs h.valid.positive.le).trans_eq
  rw [div_eq_mul_inv _ (m ^ (-(4:ℝ)/5)), hp, density, roughSq]
  ring

private theorem smooth_sq (h : Smooth q x) {z : Point → State} {f : Fin 2 → Point → State}
    (hz : ContDiffAt ℝ 1 z x) (hf : ∀ i, ContDiffAt ℝ 1 (f i) x) :
    ContDiffAt ℝ 1 (fun y => Coupling.square (A q y) (z y) (fun i => f i y)) x :=
  ((h.frame.A.clm_apply hz).clm_apply hz).add
    (ContDiffAt.sum (s := Finset.univ) (f := fun i y => A q y (f i y) (f i y))
      fun i _ => (h.frame.A.clm_apply (hf i)).clm_apply (hf i))

theorem fine_regular (h : Smooth q x) (α : Word) : ContinuousAt (fineSq q α) x := by
  have hh := ((h.remainder_smooth α).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).snd.fst
  have hc (i) : ContDiffAt ℝ 1 (fun z => (F q α z).compat i) x :=
    contDiffAt_pi.mp hh.snd.fst i
  have hk (i) : ContDiffAt ℝ 1 (fun z => (F q α z).k i) x :=
    contDiffAt_pi.mp hh.snd.snd i
  have hz : ContDiffAt ℝ 1 (FZ q α) x :=
    h.frame.M.clm_apply (hh.fst.add (ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (base q).C i z ((F q α z).compat i))
      (fun i _ => (h.frame.C i).clm_apply (hc i))))
  have hy (i) : ContDiffAt ℝ 1 (FB q α i) x :=
    (h.frame.M.clm_apply (hc i)).sub ((hk i).smul h.frame.R)
  exact (smooth_sq h hz hy).continuousAt

theorem rough_regular (h : Smooth q x) (α : Word) : ContinuousAt (roughSq q α) x := by
  have he := ((h.error_smooth α).of_le (show (1:WithTop ℕ∞) ≤ ∞ by simp)).snd
  have hw (i) : ContDiffAt ℝ 1 (fun z => (source q α z).w i) x :=
    contDiffAt_pi.mp he.snd.snd.fst i
  have hk (i) : ContDiffAt ℝ 1 (fun z => (source q α z).k i) x :=
    contDiffAt_pi.mp he.fst.snd.snd i
  have hf (i) : ContDiffAt ℝ 1 (RB q α i) x := (hw i).sub ((hk i).smul h.frame.V)
  have hz : ContDiffAt ℝ 1 (RZ q α) x :=
    ContDiffAt.sum (s := Finset.univ)
      (f := fun i z => (base q).C i z (RB q α i z))
      (fun i _ => (h.frame.C i).clm_apply (hf i))
  exact h.frame.J.continuousAt.mul (smooth_sq h hz hf).continuousAt


variable {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H t : ℝ}
  {N : ℕ}

def amount (b : Box) (q : Chart) (α : Word) (t : ℝ) :=
  μ b q t ^ ((3:ℝ)/5) * b.mass (fineSq q α) t +
  μ b q t ^ ((8:ℝ)/5) * b.mass (roughSq q α) t

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem fine_joint (α : Word) : b.Joint (fineSq q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => fine_regular (h.smooth t ht z hz) α

theorem rough_joint (α : Word) : b.Joint (roughSq q α) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => rough_regular (h.smooth t ht z hz) α

theorem fine_slice (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (fineWork q α) t ≤ μ b q t ^ (-(4:ℝ)/5) *
      (energy b q α t + μ b q t ^ ((3:ℝ)/5) * b.mass (fineSq q α) t) := by
  have hm := h.clock.pos t ht
  have hw := (h.top_current α).joint .t
  have hg := (h.fine_joint α).const_mul (μ b q t ^ ((3:ℝ)/5))
  rw [energy, ← b.mass_const_mul (μ b q t ^ ((3:ℝ)/5)), ← hw.mass_add hg ht,
    ← b.mass_const_mul]
  apply MeasureTheory.setIntegral_mono_on ((h.toStrip.fine_joint α).integrable ht)
    (((hw.add hg).const_mul _).integrable ht) measurableSet_Icc
  exact fun z hz => mul_le_mul_of_nonneg_left
    (fine_estimate (h.smooth _ ht z hz) hm (h.lower ht hz) α) (sq_nonneg _)

theorem rough_slice (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (roughWork q α) t ≤ μ b q t ^ (-(4:ℝ)/5) *
      (energy b q α t + μ b q t ^ ((8:ℝ)/5) * b.mass (roughSq q α) t) := by
  have hm := h.clock.pos t ht
  have hw := (h.top_current α).joint .t
  have hg := (h.rough_joint α).const_mul (μ b q t ^ ((8:ℝ)/5))
  rw [energy, ← b.mass_const_mul (μ b q t ^ ((8:ℝ)/5)), ← hw.mass_add hg ht,
    ← b.mass_const_mul]
  apply MeasureTheory.setIntegral_mono_on ((h.toStrip.rough_joint α).integrable ht)
    (((hw.add hg).const_mul _).integrable ht) measurableSet_Icc
  exact fun z hz => mul_le_mul_of_nonneg_left
    (rough_estimate (h.smooth _ ht z hz) hm α) (sq_nonneg _)

theorem work_slice (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (remaining q α) t ≤ |b.mass (mixed q α) t| +
      μ b q t ^ (-(4:ℝ)/5) * (2 * energy b q α t + amount b q α t) := by
  have hm := h.mixed_joint α
  have hf := h.toStrip.fine_joint α
  unfold remaining
  rw [(hm.add hf).mass_add (h.toStrip.rough_joint α) ht, hm.mass_add hf ht,
    add_assoc]
  exact add_le_add (le_abs_self _)
    ((add_le_add (h.fine_slice ht α) (h.rough_slice ht α)).trans_eq (by unfold amount; ring))

theorem mu_le_one (ht : t ∈ Icc b.start b.stop) : μ b q t ≤ 1 :=
  let hz := left_mem_Icc.mpr b.sides
  (h.lower ht hz).trans (h.upper t ht _ hz)

theorem value_nonneg (ht : t ∈ Icc b.start b.stop) (α : Word) :
    0 ≤ b.mass (valueSq q α) t :=
  PressureEnergy.Box.mass_nonneg (fun t ht z hz =>
    mul_nonneg (h.smooth t ht z hz).valid.positive.le (sq_nonneg _)) ht

theorem mixed_loss (g : Envelope q.e u r H) (hH : 0 < H)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Icc b.start b.stop) (hα : α.length = N) :
    weight b q N α t * |b.mass (mixed q α) t| ≤
      (N:ℝ) * ((1+1/20)*c₀) * μ b q t ^ (-(4:ℝ)/5) *
        (weight b q N α t * energy b q α t +
          gainCost H R * b.mass (shiftedSq b q N α t) t) := by
  rw [h.mass_shifted N α ht]
  apply (h.mixed_integrated g hH hN ht α).trans
  have hs : 0 ≤ (1+1/20)*c₀ := mul_nonneg (by norm_num) h.rate.le
  have hp : count α ≤ N := by
    unfold count
    exact_mod_cast List.count_le_length.trans_eq hα
  have he := Real.rpow_le_rpow_of_exponent_ge (h.clock.pos t ht) (h.mu_le_one ht)
    (show -(4:ℝ)/5 ≤ -(7:ℝ)/10 by norm_num)
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hp hs) he
    (Real.rpow_pos_of_pos (h.clock.pos t ht) _).le (mul_nonneg (Nat.cast_nonneg _) hs))
    (add_nonneg (mul_nonneg (h.weight_nonneg ht N α) (h.energy_nonneg ht α))
      (mul_nonneg (gainCost_nonneg hH.le R)
        (Finset.sum_nonneg fun i _ => mul_nonneg (h.weight_nonneg ht N _)
          (h.value_nonneg ht _))))

end Tube

end MHDFourCusp.MHD.PressureWord.Top
end
