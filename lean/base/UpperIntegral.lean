import StripIntegration
import VolumeIntegral
import FluxBudget

/-!
# The integral of the top order remainder

The volume bound controls the remainder plus the spatial divergence.
Subtracting the divergence adds the signed integral of the normal flux
against the derivative of the squared cutoff. Its one-sided bound
suffices since each squared weight lies between zero and one.
-/

namespace Cusp.StripNorm
open MeasureTheory Weights Frame Set
noncomputable section

theorem upper_integral_word {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
    {χ f g : Ω → ℝ} {w μ F B ε V D₁ : ℝ}
    (hw : 0 ≤ w) (hw1 : w ≤ 1) (hm : 0 < μ) (hV : 0 ≤ V) (hD : 0 ≤ D₁)
    (iv : Integrable (fun z => χ z ^ 2 * (f z + g z)) m)
    (idiv : Integrable (fun z => χ z ^ 2 * g z) m)
    (vol : w * (∫ z, |χ z ^ 2 * (f z + g z)| ∂m) ≤ V * μ ^ (-(4:ℝ)/5) * F ^ 2)
    (eq : (∫ z, χ z ^ 2 * g z ∂m) = -B) (hb : B ≤ D₁ * ε ^ 2) :
    w * (∫ z, χ z ^ 2 * f z ∂m) ≤ (V + D₁) * (μ ^ (-(4:ℝ)/5) * F ^ 2 + ε ^ 2) := by
  have he : (∫ z, χ z ^ 2 * f z ∂m) =
      (∫ z, χ z ^ 2 * (f z + g z) ∂m) + B := by
    calc
      _ = ∫ z, χ z ^ 2 * (f z + g z) - χ z ^ 2 * g z ∂m := by
        simp only [mul_add, add_sub_cancel_right]
      _ = _ := by rw [integral_sub iv idiv, eq, sub_neg_eq_add]
  have hv := (mul_le_mul_of_nonneg_left
    (integral_mono iv iv.abs (fun _ => le_abs_self _)) hw).trans vol
  have hc := (mul_le_mul_of_nonneg_left hb hw).trans
    (mul_le_of_le_one_left (mul_nonneg hD (sq_nonneg ε)) hw1)
  rw [he, mul_add]
  refine (add_le_add hv hc).trans ?_
  linarith only [mul_nonneg hV (sq_nonneg ε), mul_nonneg hD
    (mul_nonneg (Real.rpow_pos_of_pos hm (-(4:ℝ)/5)).le (sq_nonneg F))]

namespace Window

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ cut : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ} {face : ι → Ω → Ω → Prop}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C ε V D₁ : ℝ}

theorem top_integral
    (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁) (hcut : Continuous cut)
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hV : 0 ≤ V) (hD : 0 ≤ D₁)
    (vol : ∀ α : List κ, α.length ≤ N →
      Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, |χ z ^ 2 *
        (chartRemainder e t a y q r φ ψ b S α (X τ z) +
          chartDivergence e t a y q r b S α (X τ z))| ∂m) ≤
        V * (μ τ)^(-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2)
    (boundary : ∀ α : List κ, α.length = N →
        (∫ z, cut z * (chartFlux e q r b S α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₁ * ε ^ 2) :
    Orders.weighted (topWords κ N) (topPower d N t) (μ τ)
      (fun α => ∫ z, χ z ^ 2 * chartRemainder e t a y q r φ ψ b S α (X τ z) ∂m) ≤
      ((topWords κ N).card : ℝ) * (V + D₁) *
        (μ τ ^ (-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 + ε ^ 2) := by
  have hm := w.slab.pos τ ht
  have hi : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  unfold Orders.weighted
  rw [mul_assoc ((topWords κ N).card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun α hα => ?_
  have hn := mem_topWords.mp hα
  rw [top_power_weight d t hm hn]
  have hw : Exchange.weight (μ τ) (s₀ d) t α ≤ 1 :=
    Real.rpow_le_one hm.le hi (b_nonneg _ _ _)
  have hw2 : Exchange.weight (μ τ) (s₀ d) t α ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (Exchange.weight_pos hm (s₀ d) t α).le hw 2).trans_eq (one_pow 2)
  have hd := Spatial.integrable_slice m ((w.cutoff.pow 2).mul (w.divergence_continuous ht h α))
  exact upper_integral_word (χ := χ)
    (f := fun z => chartRemainder e t a y q r φ ψ b S α (X τ z))
    (g := fun z => chartDivergence e t a y q r b S α (X τ z))
    (sq_nonneg _) hw2 hm hV hD (vol α hn.le).1 hd (vol α hn.le).2
    (w.integrate_divergence law periodic hcut ht α) (boundary α hn)

end Window
end
end Cusp.StripNorm
