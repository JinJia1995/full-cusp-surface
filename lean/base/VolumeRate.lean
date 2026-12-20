import VolumeIntegral
import IntegralBudget

/-!
# One bound for each derivative word, from zero to the top order

At each point the volume part is the time derivative of the base
energy plus the geometric divergence. We use the equivalent expression
with both divergences so the same identity applies at either order.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}
namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [Nonempty Ω] in
theorem graph_volume_integrable (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) :
    Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) m := by
  have hi := (w.top_integrable ht h α).2
  simp only [w.chart_remainder ht h] at hi
  have hd := Spatial.integrable_slice m ((w.cutoff.pow 2).mul (w.divergence_continuous ht h α))
  simp only [mul_add]
  exact hi.add hd

variable {Lv Ce : ℝ}

omit [Nonempty Ω] in
theorem value_moment (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hp : ContDiff ℝ ∞ ψ) (hr : ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (α : List κ) (hv : Exchange.weight (μ τ) (s₀ d) t α * Exchange.size m (J τ)
        (fun z => mixed e α ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)) ≤
      Lv * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)) :
    Integrable (fun z => J τ z * ‖mixed e α
        ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)‖^2) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, J τ z * ‖mixed e α
        ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)‖^2 ∂m) ≤
        Lv^2 * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 := by
  let f := fun z => mixed e α ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)
  have he : f = directional e t (ValuePair.column e α q r φ ψ) ∘ X τ :=
    funext fun z => (ValueRate.rate_eq α w.graph w.ref (h z).position hp
      (ValueRate.equations_of_evolution (h z).evolution) (hr z)).symm
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have cf : Continuous f := by
    rw [he]
    exact (Composition.smooth e [t] (Composition.smooth e α
      (ValueRate.values_smooth w.slab.field w.slab.position))).continuous.comp hx
  have hs := pow_le_pow_left₀ (mul_nonneg
    (Exchange.weight_pos (w.slab.pos τ ht) (s₀ d) t α).le (Real.sqrt_nonneg _)) hv 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun z =>
    mul_nonneg (w.slab.jpos τ ht z).le (sq_nonneg _))] at hs
  exact ⟨Spatial.integrable_slice m (hj.mul (cf.norm.pow 2)), hs⟩

set_option maxHeartbeats 800000 in
omit [Nonempty Ω] in
theorem graph_volume_rate (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hp : ContDiff ℝ ∞ ψ) (hr : ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hR : 0 ≤ R) (α : List κ) (ha : α.length ≤ N)
    (hv : Exchange.weight (μ τ) (s₀ d) t α * Exchange.size m (J τ)
        (fun z => mixed e α ((ValueRate.rhs b ∘ q) - (ValueRate.rhs b ∘ r)) (X τ z)) ≤
      Lv * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ))
    (he : Integrable (fun z => rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z)))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, rawSquare (rowError (b.coeff (q (X τ z))) (lineData e t a y q r α (X τ z))) ∂m) ≤
        Ce * (μ τ) ^ (-(8:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2)
    (hc : ∀ z, let x := X τ z
      let c := b.coeff (q x)
      let u := column (mixed e α (q-r) x)
      let Δ := lineVariation e t a y b q x
      let P := GeoFlux.forms c (S (q x)) (lines e t a y b q r α x) (lineSymm e t a y S q x)
      |GeoFlux.coefficients P c Δ u| ≤ R * μ τ ^ (-(1:ℝ)/2) *
        density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z))) :
    Integrable (fun z => χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, |χ z ^ 2 * (chartRemainder e t a y q r φ ψ b S α (X τ z) +
        chartDivergence e t a y q r b S α (X τ z))| ∂m) ≤
        volumeFactor (testedCost M H) R (geoSourceCost ι M H) Lv Ce * (μ τ)^(-(4:ℝ)/5) * (stripSize m μ J d N e t X (q - r) (φ - ψ) τ)^2 := by
  have iv := w.graph_volume_integrable ht h α
  have hd := w.word_mass ht α ha
  have hs := w.value_moment ht h hp hr α hv
  exact ⟨iv, volume_integral (w.slab.pos τ ht) (zero_le_one.trans w.test.one) hR
    (geoSourceCost_nonneg ι M H) (sq_nonneg _) hd.1 hs.1 he.1 iv hd.2 hs.2 he.2
    (fun z => w.graph_volume_point ht h hp hr hR α z (hc z))⟩

end Window
end
end Cusp.StripNorm
