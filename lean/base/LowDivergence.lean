import LowSpatialSmooth
import StripIntegration
import LowSpatialSum

/-!
# Integration of the signed lower order divergence

The transverse flux involves Y alone, so its traces agree without
any periodicity condition on the normal multiplier. In the label
direction the multiplier enters the collar term with its original sign.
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
variable {cut : Ω → ℝ} {face : ι → Ω → Ω → Prop} {D₂ : ℝ}

set_option maxHeartbeats 800000 in
omit [Nonempty Ω] [Fintype κ] [DecidableEq κ] in
theorem integrate_lower
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁)
    (hcut : Continuous cut) (ht : τ ∈ Icc t₀ t₁)
    (hη : ∀ z, ContDiffAt ℝ 1 η (X τ z)) (α : List κ) :
    Integrable (fun z => -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z))) m ∧
    (∫ z, -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z)) ∂m) =
      (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hb (z : Ω) := w.test.regular _ (w.here τ ht z)
  have hs (z : Ω) := w.metric _ (w.here τ ht z)
  obtain ⟨ig,ibg,hg⟩ := law.integrate_flux w.cutoff hcut ht hx (chartGeoFlux e q r b S α)
    (fun ν z => chartGeoFlux_smooth e α ν w.graph w.ref (hb z) (hs z))
    (fun i z v hz => by
      unfold chartGeoFlux
      rw [periodic.graph τ ht i z v hz, periodic.field τ ht i z v hz α])
  obtain ⟨il,ibl,hl⟩ := law.integrate_flux w.cutoff hcut ht hx (chartLower e q r b S η α)
    (fun ν z => chartLower_smooth e α ν w.graph w.ref (hb z) (hs z) (hη z))
    (fun i z v hz => by
      simp only [chartLower, lowerPair, periodic.graph τ ht i z v hz,
        periodic.field τ ht i z v hz α])
  unfold lowerDivergence
  simp only [mul_add] at ig il hg hl ⊢
  refine ⟨(il.add ig).neg, ?_⟩
  rw [integral_neg, integral_add il ig, integral_add ibl ibg, hl, hg, neg_add, neg_neg, neg_neg]

theorem integrate_lower_sum
    (law : StripIntegration m e a y X χ cut t₀ t₁ face)
    (periodic : Periodic face e q r X t₀ t₁)
    (hcut : Continuous cut) (ht : τ ∈ Icc t₀ t₁)
    (hη : ∀ z, ContDiffAt ℝ 1 η (X τ z)) (hD : 0 ≤ D₂)
    (boundary : ∀ α : List κ, α.length ≤ N →
      (∫ z, cut z * (chartLower e q r b S η α .a (X τ z) +
          chartGeoFlux e q r b S α .a (X τ z)) ∂m) ≤ D₂ * ε^2) :
    Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z)))) m ∧
    (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) (μ τ)
      (fun α => -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z))) ∂m) ≤
        ((lowWords κ N).card : ℝ) * D₂ * ε^2 := by
  have h1 : μ τ ≤ 1 := by
    obtain ⟨z⟩ := ‹Nonempty Ω›
    exact (w.slab.lower τ ht z).trans (w.slab.upper τ ht z)
  apply low_sum_boundary d N t (w.slab.pos τ ht) h1 hD
    (fun α z => -(χ z ^ 2 * lowerDivergence e a y q r b S η α (X τ z)))
  intro α ha
  obtain ⟨hi,he⟩ := w.integrate_lower law periodic hcut ht hη α
  exact ⟨hi,he.trans_le (boundary α ha)⟩

end Window
end
end Cusp.StripNorm
