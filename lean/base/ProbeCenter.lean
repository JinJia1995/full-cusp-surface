import CoreMass
import PairField
import WeightCut

/-!
# The central Q integral from continuous weights

The test on the full slice first gives an estimate on a measurable
region in terms of the field on that same region. Recovery replaces
the field integral by the Z and Y squares plus the base energy.
The minimum spacing is at most one, so the localization error also
pays for that base energy.
-/

namespace Cusp.StripNorm
open MeasureTheory Frame Set

theorem probe_recovery {μ B I Z F : ℝ} (hm : 0 < μ) (hi : μ ≤ 1)
    (hB : 0 ≤ B) (hz : 0 ≤ Z) (hr : I ≤ B * (Z + F ^ 2)) :
    I + μ ^ (-(3:ℝ)/5) * F ^ 2 ≤ (B + 1) * (Z + μ ^ (-(3:ℝ)/5) * F ^ 2) := by
  have hp : 1 ≤ μ ^ (-(3:ℝ)/5) := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hm hi
      (show -(3:ℝ)/5 ≤ 0 by norm_num)
  rw [add_mul, one_mul]
  exact add_le_add (hr.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) hp)) hB))
    (le_add_of_nonneg_left hz)

namespace Window

variable {κ ι E D Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {d N : ℕ} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {e : κ → D} {t a : κ} {y : ι → κ}
  {X : ℝ → Ω → D} {q r : D → Q ι E} {φ ψ η : D → ℝ} {χ : Ω → ℝ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {B : Finset (List κ)} {C t₀ t₁ τ M H : ℝ} {center : Set Ω}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem output_cont (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) :
    Continuous (coreOutput d N (μ τ) e t a y b q r (X τ)) := by
  unfold coreOutput Orders.weighted
  exact continuous_finset_sum _ fun α _ =>
    continuous_const.mul ((w.q_continuous ht h α).norm.pow 2)

theorem coreZY_nonneg (ht : τ ∈ Icc t₀ t₁) (center : Set Ω) (z : Ω) :
    0 ≤ coreZY center d N (μ τ) e t b q r S (X τ) z :=
  Set.indicator_nonneg (fun v _ => centralDensity_nonneg μ d N e t X q r b S τ
    (w.slab.pos τ ht).le (fun u => form_nonneg (w.test.form _ (w.here τ ht u))) v) z

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω]

theorem q_local {B₁ C₁ : ℝ} (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (hc : MeasurableSet center)
    (hB : 0 ≤ B₁) (hC : 0 ≤ C₁)
    (hr : (∫ z, center.indicator (coreInput d N (μ τ) e t q r (X τ)) z ∂m) ≤
      B₁ * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
        (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2))
    (test : ∀ η : Ω → ℝ, Continuous η → (∀ z, μ τ ≤ η z) →
      (∀ z, η z ≤ μ τ ^ ((3:ℝ)/5)) →
      (∫ z, η z * coreInput d N (μ τ) e t q r (X τ) z ∂m) ≤
        2 * (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2 →
      (∫ z, η z * coreOutput d N (μ τ) e t a y b q r (X τ) z ∂m) ≤
        C₁ * (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2) :
    (∫ z, coreQ center d N (μ τ) e t a y b q r (X τ) z ∂m) ≤
      C₁ * (B₁ + 1) * ((∫ z, coreZY center d N (μ τ) e t b q r S (X τ) z ∂m) +
        μ τ ^ (-(3:ℝ)/5) * (stripSize m μ J d N e t X (q-r) (φ-ψ) τ) ^ 2) := by
  have hm := w.slab.pos τ ht
  have hi : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  have hs := weight_local hm hi hC (w.input_cont ht) (w.output_cont ht h)
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg hm.le _) (sq_nonneg _))
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (Real.rpow_nonneg hm.le _) (sq_nonneg _))
    (w.input_mass ht) test hc
  rw [mul_assoc C₁]
  exact hs.trans (mul_le_mul_of_nonneg_left
    (probe_recovery hm hi hB (integral_nonneg (w.coreZY_nonneg ht center)) hr) hC)

end Window
end Cusp.StripNorm
