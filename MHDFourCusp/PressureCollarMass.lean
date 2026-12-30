import MHDFourCusp.PressureCollarRange

/-!
# The integral of the normal flux

Only points where the derivative of the cut-off weight is nonzero
enter the estimate. The coefficient of the integral is its total
variation integrated over the transverse cell.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Hierarchy
open Cusp Set Filter Topology
open PressureRows (Chart)
open PressureEnergy (Box event)
open PressureEnergy.Solution (graph)
open StripNorm (UniformTest topWords lowPower)
open scoped ContDiff
open Top (Tube μ)

variable {q : Chart} {b : Box} {cut : ℝ → ℝ} {u : State} {r R D c₀ t : ℝ}
  {ν j P B : ℝ} {N : ℕ} {α : Word} {x : Point} {K : Set Q} {M H : ℝ}
open MeasureTheory
open PressureEnergy (Flux)

def cutVariation (b : Box) := ∫ z in Icc b.lo b.hi, |b.slope z|

theorem cutVariation_nonneg (b : Box) : 0 ≤ cutVariation b :=
  integral_nonneg fun _ => abs_nonneg _

theorem collar_integral {F : Flux} {A : ℝ}
    (hf : ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 → |F .a (event t z)| ≤ A) :
    |b.collar F t| ≤ cutVariation b * A := by
  rw [Box.collar,← Real.norm_eq_abs,cutVariation,← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((b.slope_cont.abs.mul continuous_const).integrableOn_Icc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Real.norm_eq_abs,abs_mul]
  by_cases he : b.slope z = 0
  · rw [he,abs_zero,zero_mul,zero_mul]
  exact mul_le_mul_of_nonneg_left (hf z hz he) (abs_nonneg _)

def CollarData (b : Box) (q : Chart) (cut : ℝ → ℝ) (ν : ℝ) (N : ℕ) (j B t : ℝ) : Prop :=
  ∀ z ∈ Icc b.lo b.hi, b.slope z ≠ 0 →
    j ≤ q.J (event t z) ∧ |(graph q cut ν).fields.m (event t z)| ≤ 1/2 ∧
      ∀ α ∈ positive N, ‖jet α (state q) (event t z)‖ ≤ B

def oneCollar (b : Box) (P B : ℝ) := cutVariation b * (P * B^2)

theorem oneCollar_nonneg (hp : 0 ≤ P) (b : Box) (B : ℝ) : 0 ≤ oneCollar b P B :=
  mul_nonneg (cutVariation_nonneg b) (mul_nonneg hp (sq_nonneg _))

variable (h : Tube b q cut u r R D c₀)
include h

theorem collar_word (ht : t ∈ Icc b.start b.stop) (hp : 0 ≤ P)
    (p : CollarRange q.e K j P) (hk : b.On (fun x => state q x ∈ K))
    (v : CollarData b q cut ν N j B t) (hα : α ∈ positive N) :
    |b.collar (Geometry.current q α) t| ≤ oneCollar b P B ∧
    |b.collar ((graph q cut ν).current (field q α)) t| ≤ oneCollar b P B ∧
    |b.collar (Top.current q α) t| ≤ oneCollar b P B := by
  have hh (z) (hz : z ∈ Icc b.lo b.hi) (he : b.slope z ≠ 0) :
      |Geometry.current q α .a (event t z)| ≤ P * B^2 ∧
      |(graph q cut ν).current (field q α) .a (event t z)| ≤ P * B^2 ∧
      |Top.current q α .a (event t z)| ≤ P * B^2 := by
    obtain ⟨hj,hm,hw⟩ := v z hz he
    obtain ⟨hg,hl,hu⟩ := p rfl (h.smooth t ht z hz) (hk t ht z hz) hj cut ν hm α
    have hr := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hw α hα) 2) hp
    exact ⟨hg.trans hr,hl.trans hr,hu.trans hr⟩
  exact ⟨collar_integral fun z hz he => (hh z hz he).1,
    collar_integral fun z hz he => (hh z hz he).2.1,
    collar_integral fun z hz he => (hh z hz he).2.2⟩

end MHDFourCusp.MHD.PressureWord.Hierarchy
end
