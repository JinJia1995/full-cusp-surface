import MHDFourCusp.PressureExchange

/-!
# The mixed pairing costs μ^(-7/10)

After exchanging one time derivative, the worst power 1/J is improved
by μ^(3/10). We estimate the pairing in the MHD metric, before
integration. The value terms on the right involve only derivatives
of the smooth functions in the two value equations.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top
open Cusp Filter Topology Set
open PressureRows (Chart Eigen)
open PressureEnergy (event Box)
open StripNorm (topWords topPower mem_topWords)

private theorem scaled_cross {J m w S z T G L : ℝ} {V W : Fin 2 → ℝ}
    (hm : 0 < m) (hj : m ≤ J) (hw : 0 ≤ w) (hz : 0 ≤ z) (hs : z ≤ S)
    (hg : 0 ≤ G) (hv : ∀ i, 0 ≤ V i) (hL : L ≤ G * ∑ i, V i)
    (he : ∀ i, w = (m ^ ((3:ℝ)/10))^2 * W i)
    (hy : T ≤ m ^ ((3:ℝ)/10) * z + L / m ^ ((3:ℝ)/10)) :
    w * T ≤ m ^ (-(7:ℝ)/10) * (w * (J*S) + G * ∑ i, W i * (J * V i)) := by
  let r := m ^ ((3:ℝ)/10)
  let k := m ^ (-(7:ℝ)/10)
  have hr : 0 < r := Real.rpow_pos_of_pos hm _
  have hk : 0 < k := Real.rpow_pos_of_pos hm _
  have hrk : r = k * m := by
    unfold r k
    conv_rhs =>
      rhs
      rw [← Real.rpow_one m]
    rw [← Real.rpow_add hm]
    norm_num
  have hz' : w * (r*z) ≤ k * (w * (J*S)) := by
    have hl := mul_le_mul hj hs hz (hm.le.trans hj)
    rw [hrk]
    calc
      _ = w*k * (m*z) := by ring
      _ ≤ w*k * (J*S) := mul_le_mul_of_nonneg_left hl (mul_nonneg hw hk.le)
      _ = _ := by ring
  have hi (i) : w * V i / r ≤ k * (W i * (J * V i)) := by
    have he' := he i
    change w = r^2 * W i at he'
    have hw' : 0 ≤ W i := nonneg_of_mul_nonneg_right (he' ▸ hw) (by positivity : 0 < r^2)
    calc
      _ = r * W i * V i := by rw [he']; field_simp; ring
      _ = k * (W i * (m * V i)) := by rw [hrk]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hj (hv i)) hw') hk.le
  have ht : w * (L/r) ≤ k * (G * ∑ i, W i * (J * V i)) := by
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hL hr.le) hw).trans
    calc
      _ = G * ∑ i, w * V i / r := by simp only [Fin.sum_univ_two]; ring
      _ ≤ G * ∑ i, k * (W i * (J * V i)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hi i) hg
      _ = _ := by rw [← Finset.mul_sum]; ring
  apply (mul_le_mul_of_nonneg_left hy hw).trans
  rw [mul_add,mul_add (m ^ (-(7:ℝ)/10))]
  exact add_le_add hz' ht


variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ H t : ℝ}
  {N : ℕ} {α : Word}

def shiftedSq (b : Box) (q : Chart) (N : ℕ) (α : Word) (t : ℝ) (x : Point) :=
  ∑ i, weight b q N (shift α i) t * valueSq q (shift α i) x

def factor (b : Box) (q : Chart) (α : Word) (t c₀ : ℝ) :=
  count α * ((1+1/20)*c₀) * μ b q t ^ (-(7:ℝ)/10)

namespace Tube
variable (h : Tube b q cut u r R D c₀)
include h

theorem mixed_pointwise (g : Envelope q.e u r H) (hH : 0 < H)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Icc b.start b.stop) (α : Word)
    {z : PressureEnergy.Space} (hz : z ∈ Icc b.lo b.hi) :
    let x := event t z
    weight b q N α t * |mixed q α x| ≤ factor b q α t c₀ *
      (weight b q N α t * current q α .t x + gainCost H R * Top.shiftedSq b q N α t x) := by
  intro x
  by_cases hp : none ∈ α
  case neg =>
    simp [factor,count,Top.mixed,Coupling.mixed,List.count_eq_zero_of_not_mem hp]
  have hm := h.clock.pos t ht
  have hs := h.smooth t ht z hz
  have hu := hs.valid.ambient
  have hy := Coupling.form_young (A q x) (metric_comm _) (ConeSpeed.metric_nonneg hu)
    (Z q α x) (image q α x) (Real.rpow_pos_of_pos hm ((3:ℝ)/10))
  have hb := image_estimate g (h.close t ht z hz) (h.bounded t ht z hz) hp hs
  have hZ : 0 ≤ A q x (Z q α x) (Z q α x) := ConeSpeed.metric_nonneg hu _
  have hw : A q x (Z q α x) (Z q α x) ≤ normSq q α x :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => ConeSpeed.metric_nonneg hu _)
  have hG := scaled_cross hm (h.lower ht hz) (h.weight_nonneg ht N α) hZ hw
    (gainCost_nonneg hH.le R) (fun _ => sq_nonneg _) hb (fun i => gain hm hN hp i) hy
  have hd : |dJ q x .t| ≤ (1 + 1/20) * c₀ := by
    rw [abs_of_nonpos (neg_nonneg.mp (h.rate.le.trans (h.falls _ ht _ hz)))]
    exact h.narrow _ ht _ hz
  have hc : 0 ≤ count α := Nat.cast_nonneg _
  have he : mixed q α x = count α * dJ q x .t *
      (2 * A q x (Z q α x) (image q α x)) := by
    change 2 * count α * dJ q x .t * A q x (Z q α x) (image q α x) = _
    ring
  rw [he, abs_mul,abs_mul,abs_of_nonneg hc,mul_left_comm, density, factor, mul_assoc
    (count α * ((1+1/20)*c₀))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd hc) hG
    (mul_nonneg (h.weight_nonneg ht N α) (abs_nonneg _)) (mul_nonneg hc
      (mul_nonneg (by norm_num) h.rate.le))


theorem value_joint (β : Word) : b.Joint (valueSq q β) :=
  PressureEnergy.Box.Joint.of_at fun t ht z hz => (h.smooth t ht z hz).value_cont β

theorem shifted_joint (N : ℕ) (α : Word) (t : ℝ) : b.Joint (shiftedSq b q N α t) := by
  unfold shiftedSq
  simp only [Fin.sum_univ_two]
  exact ((h.value_joint (shift α 0)).const_mul _).add
    ((h.value_joint (shift α 1)).const_mul _)

theorem mass_shifted (N : ℕ) (α : Word) (ht : t ∈ Icc b.start b.stop) :
    b.mass (shiftedSq b q N α t) t =
      ∑ i, weight b q N (shift α i) t * b.mass (valueSq q (shift α i)) t := by
  unfold shiftedSq
  simp only [Fin.sum_univ_two]
  rw [← b.mass_const_mul, ← b.mass_const_mul, ←
    ((h.value_joint _).const_mul _).mass_add ((h.value_joint _).const_mul _) ht]

theorem mixed_integrated (g : Envelope q.e u r H) (hH : 0 < H)
    (hN : 2 ≤ 9/10 * (N:ℝ) - 6/5 * Weights.s₀ 3)
    (ht : t ∈ Icc b.start b.stop) (α : Word) :
    weight b q N α t * |b.mass (mixed q α) t| ≤ factor b q α t c₀ *
      (weight b q N α t * energy b q α t +
        gainCost H R * ∑ i, weight b q N (shift α i) t * b.mass (valueSq q (shift α i)) t) := by
  have hw := h.weight_nonneg ht N α
  have hx : |b.mass (mixed q α) t| ≤ b.mass (fun z => |mixed q α z|) t := by
    unfold PressureEnergy.Box.mass
    refine MeasureTheory.abs_integral_le_integral_abs.trans_eq ?_
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
    intro z hz
    exact (abs_mul _ _).trans (congrArg (· * _) (abs_of_nonneg (sq_nonneg _)))
  have ha : b.Joint (fun z => |mixed q α z|) := (h.mixed_joint α).abs
  let k := factor b q α t c₀
  let w := weight b q N α t
  have hj := ((h.top_current α).joint .t).const_mul w
  have hs := (h.shifted_joint N α t).const_mul (gainCost H R)
  have hh : b.mass (fun z => w * |mixed q α z|) t ≤
      b.mass (fun z => k * (w * current q α .t z + gainCost H R * shiftedSq b q N α t z)) t := by
    apply MeasureTheory.setIntegral_mono_on ((ha.const_mul w).integrable ht)
      (((hj.add hs).const_mul k).integrable ht) measurableSet_Icc
    exact fun z hz => mul_le_mul_of_nonneg_left (h.mixed_pointwise g hH hN ht α hz) (sq_nonneg _)
  rw [b.mass_const_mul, b.mass_const_mul, hj.mass_add hs ht, b.mass_const_mul,
    b.mass_const_mul,h.mass_shifted _ _ ht] at hh
  exact (mul_le_mul_of_nonneg_left hx hw).trans hh

end Tube
end MHDFourCusp.MHD.PressureWord.Top
end
