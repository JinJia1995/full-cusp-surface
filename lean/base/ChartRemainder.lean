import FluxContinuous
import GraphBudget

/-!
# The integral left after estimating the top state pairings

Express the integrand entirely in terms of the graph, the reference and
the symmetrizer. This expression contains no selection of a local source
and no bound on a commutator.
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

def chartRemainder (e : κ → D) (t a : κ) (y : ι → κ) (q r : D → Q ι E)
    (φ ψ : D → ℝ) (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (α : List κ) (x : D) : ℝ :=
  directional e t (baseSquare e q r φ ψ b S α) x -
    (directional e a (chartFlux e q r b S α .a) x +
      ∑ i, directional e (y i) (chartFlux e q r b S α (.y i)) x)

omit [Fintype κ] [DecidableEq κ] in
theorem scalar_line (e : κ → D) (i : κ) {f : D → ℝ} (hf : ContDiffAt ℝ 1 f x) :
    deriv (f ∘ FromGraph.line x (e i)) 0 = directional e i f x :=
  (((hf.differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt_of_eq
    0 (FromGraph.line_deriv x (e i)) (FromGraph.line_zero x (e i)).symm).deriv)

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω] in
theorem chart_remainder (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (z : Ω) :
    (topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)) α z).fluxRest =
      χ z ^ 2 * chartRemainder e t a y q r φ ψ b S α (X τ z) := by
  have hs := w.metric _ (w.here τ ht z)
  have hg := baseSquare_smooth e α w.graph w.slab.field w.slab.position
    (h z).regular hs w.norm
  have hf (ν : Column.Dir ι) := chartFlux_smooth e α ν w.graph w.ref
    (h z).regular hs (h z).positive.ne'
  let j := topJets e t a y b q r φ ψ S χ X τ h (localRows e t a y b q r (X τ)) α z
  have he (ν : Column.Dir ι) : deriv (j.flux ν) 0 =
      directional e (direction t a y ν) (chartFlux e q r b S α ν) (X τ z) :=
    scalar_line e _ (hf ν)
  have hb : j.geoRate = χ z ^ 2 * directional e t (baseSquare e q r φ ψ b S α) (X τ z) :=
    congrArg (χ z ^ 2 * ·) (scalar_line e t hg)
  change j.fluxRest = _
  simp only [TopTest.Jet.fluxRest, he, hb, chartRemainder, mul_sub]
  rfl

end Window
end
end Cusp.StripNorm
