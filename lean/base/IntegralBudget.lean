import ChartRemainder
import RemainingContinuous

/-!
# Integrability on a compact regular slice

The signed integral in the hypothesis is written in chart coordinates.
The two integrability conclusions needed in the comparison follow
from the graph and do not use that inequality.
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
  {Lv Bf Br : ℝ}
include w

omit [Nonempty Ω] in
theorem top_integrable (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) :
    let u := topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)) α
    Integrable (fun z => (u z).rest) m ∧ Integrable (fun z => (u z).fluxRest) m := by
  let u := topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)) α
  have hd : Continuous (fun z => deriv ((u z).flux .a) 0 +
      ∑ i, deriv ((u z).flux (.y i)) 0) :=
    (w.flux_continuous ht h α .a).add (continuous_finset_sum _ fun i _ =>
      w.flux_continuous ht h α (.y i))
  have hχ := w.cutoff.pow 2
  have hg := w.geo_continuous ht h α
  exact ⟨Spatial.integrable_slice m
    ((hχ.mul ((w.remaining_continuous ht h α).sub hd)).add hg),
    Spatial.integrable_slice m (hg.sub (hχ.mul hd))⟩

omit [Nonempty Ω] in
theorem integral_budget (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    {err : ℝ} (total : Orders.weighted (topWords κ N) (topPower d N t) (μ τ)
      (fun α => ∫ z, χ z ^ 2 * chartRemainder e t a y q r φ ψ b S α (X τ z) ∂m) ≤ err) :
    FluxBudget m d N t (μ τ) err (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ))) := by
  refine ⟨fun α _ => (w.top_integrable ht h α).1,
    fun α _ => (w.top_integrable ht h α).2, ?_⟩
  simp only [w.chart_remainder ht h]
  exact total

end Window
end
end Cusp.StripNorm
