import MHDFourCusp.PressureGeometry

/-!
# Value energy in the pressure chart

We differentiate the actual position and state. Their time derivatives
are the two smooth value sources, with no coefficient derivative outside
the value jet. A single half power of the minimum spacing restores the
weight J on the two squared source norms.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box Dir partialD line along_line Flux diagonal totalDiv spaceDiv event)
open Top (Vpair valueSq)
open scoped ContDiff RealInnerProductSpace

namespace Value

def density (q : Chart) (α : Word) (x : Point) :=
  ‖jet α q.U x‖^2 + ‖jet α q.Φ x‖^2

def current (q : Chart) (α : Word) : Flux
  | .t => density q α
  | .a => fun _ => 0
  | .y _ => fun _ => 0

def source (q : Chart) (α : Word) (x : Point) :=
  2 * ⟪jet α q.U x, (Vpair q α x).1⟫ + 2 * ⟪jet α q.Φ x, (Vpair q α x).2⟫

theorem along {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x : Point} {f g : Point → E} (hf : ContDiffAt ℝ ∞ f x)
    (he : step none f =ᶠ[𝓝 x] g) (α : Word) :
    HasDerivAt (fun s => jet α f (line x .t s)) (jet α g x) 0 := by
  have hd := (jet_smooth hf α).differentiableAt (by simp)
  have hp : partialD .t (jet α f) x = jet α g x := by
    rw [PressureEnergy.partial_eq hd]
    exact (commute hf α none).symm.trans (jet_congr he α).self_of_nhds
  exact (along_line hd .t).hasDerivAt.congr_deriv hp

private theorem young {m J : ℝ} (hm : 0 < m) (hj : m ≤ J) (a b : ℝ) :
    2 * (a*b) ≤ m ^ (-(1:ℝ)/2) * (a^2 + J * b^2) := by
  rw [neg_div,Real.rpow_neg hm.le, ← Real.sqrt_eq_rpow]
  apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hm)
  rw [← mul_assoc _ (Real.sqrt m)⁻¹,mul_inv_cancel₀ (Real.sqrt_pos.mpr hm).ne',one_mul]
  have hh := sq_nonneg (a - Real.sqrt m * b)
  rw [sub_sq,mul_pow,Real.sq_sqrt hm.le] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hj (sq_nonneg b)]

theorem inner_cost {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m J R : ℝ} (hm : 0 < m) (hj : m ≤ J) (u v : E) (hv : ‖v‖ ≤ R) :
    2 * ⟪u,v⟫ ≤ m ^ (-(1:ℝ)/2) * (‖u‖^2 + J * R^2) :=
  (mul_le_mul_of_nonneg_left (real_inner_le_norm u v) (by norm_num : (0:ℝ) ≤ 2)).trans
    ((young hm hj _ _).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) (hm.le.trans hj)))
      (Real.rpow_pos_of_pos hm _).le))

theorem cost {m : ℝ} {q : Chart} {x : Point} (hm : 0 < m) (hj : m ≤ q.J x) (α : Word) :
    source q α x ≤ m ^ (-(1:ℝ)/2) * (density q α x + 2 * valueSq q α x) := by
  let v := Vpair q α x
  have hu : ‖v.1‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hv : ‖v.2‖ ≤ ‖v‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  apply (add_le_add (inner_cost hm hj (jet α q.U x) v.1 hu)
    (inner_cost hm hj (jet α q.Φ x) v.2 hv)).trans_eq
  unfold density valueSq v
  ring

end Value
variable {q : Chart} {x : Point}

namespace Smooth
variable (h : Smooth q x)
include h

theorem value_current (α : Word) (j : Dir) : ContDiffAt ℝ 1 (Value.current q α j) x := by
  cases j with
  | t => exact (((jet_smooth h.U α).norm_sq ℝ).add
      ((jet_smooth h.graph α).norm_sq ℝ)).of_le (by simp)
  | a => exact contDiffAt_const
  | y i => exact contDiffAt_const

theorem value_balance (α : Word) :
    totalDiv (Value.current q α) x = Value.source q α x := by
  have hu := (Value.along h.U h.values.1 α).norm_sq
  have hp := (Value.along h.graph h.values.2 α).norm_sq
  have hh := (hu.add hp).deriv
  have hz : diagonal (Value.current q α) .t x = Value.source q α x := by
    have hd := ((h.value_current α .t).differentiableAt le_rfl)
    rw [PressureEnergy.diagonal,← PressureEnergy.partial_eq hd]
    simp only [PressureEnergy.line_zero] at hh
    have he₁ : jet α (fun z => (Top.rhs q z).1) x = (Vpair q α x).1 :=
      jet_linear h.rhs_regular (ContinuousLinearMap.fst ℝ State ℝ) α
    have he₂ : jet α (fun z => (Top.rhs q z).2) x = (Vpair q α x).2 :=
      jet_linear h.rhs_regular (ContinuousLinearMap.snd ℝ State ℝ) α
    rw [he₁,he₂] at hh
    exact hh
  rw [totalDiv,hz]
  simp [spaceDiv,PressureEnergy.diagonal,Value.current]

end Smooth

namespace Strip
variable {b : Box} {cut : ℝ → ℝ} (h : Strip b q cut)
include h

theorem values (α : Word) : b.RegularFlux (Value.current q α) where
  smooth t ht z hz := (h.smooth t ht z hz).value_current α
  periodic _ _ := rfl

theorem value_joint (α : Word) : b.Joint (Value.source q α) := by
  refine ContinuousOn.congr (h.values α).total ?_
  rintro ⟨t,z⟩ ⟨ht,hz⟩
  exact ((h.smooth t ht z hz).value_balance α).symm

theorem value_rate {t : ℝ} (ht : t ∈ Ico b.start b.stop) (α : Word) :
    HasDerivWithinAt (b.mass (Value.density q α)) (b.mass (Value.source q α) t) (Ici t) t := by
  apply ((h.values α).rate ht).congr_deriv
  have hc : b.collar (Value.current q α) t = 0 := by
    simp [PressureEnergy.Box.collar,Value.current]
  rw [hc,add_zero]
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  exact fun z hz => congrArg (b.weight z * ·)
    ((h.smooth t (Ico_subset_Icc_self ht) z hz).value_balance α)

theorem value_moment (α : Word) : b.Joint (valueSq q α) :=
  PressureEnergy.Box.Joint.of_at fun _ ht _ hz => (h.smooth _ ht _ hz).value_cont α

theorem value_estimate {t : ℝ} (ht : t ∈ Icc b.start b.stop) (α : Word) :
    b.mass (Value.source q α) t ≤ Top.μ b q t ^ (-(1:ℝ)/2) *
      (b.mass (Value.density q α) t + 2*b.mass (valueSq q α) t) := by
  have hs : b.Joint (Value.density q α) := (h.values α).joint .t
  have hg := (h.value_moment α).const_mul 2
  have hm : 0 < Top.μ b q t := by
    obtain ⟨z,hz⟩ := (h.minimum ht).1
    exact (h.smooth t ht _ z.property).valid.positive.trans_eq hz
  rw [← b.mass_const_mul (2:ℝ), ← hs.mass_add hg ht, ← b.mass_const_mul]
  apply MeasureTheory.setIntegral_mono_on ((h.value_joint α).integrable ht)
    (((hs.add hg).const_mul _).integrable ht) measurableSet_Icc
  exact fun z hz => mul_le_mul_of_nonneg_left
    (Value.cost hm (h.lower ht hz) α) (sq_nonneg _)

end Strip
end MHDFourCusp.MHD.PressureWord
end
