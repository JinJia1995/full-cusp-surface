import MultiplierJet

/-!
# Constructing multiplier data on a time slice

The scalar field η is the one in the energy. It is constant on time
lines, while its derivative along the label controls the cutoff on
the center. No flux derivatives are included in these hypotheses.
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
open Column
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {ν : ℝ} {p : LowTest.Point f}
variable {center : Set Ω}

structure MultiplierSetup (f : Coercive.Family T E) (center : Set Ω)
    (e : κ → D) (t a : κ) (q : D → Q ι E) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (Y : Ω → D) (ν : ℝ) : Prop where
  lift : ∀ z, MetricLift b S f (q (Y z))
  regular : ∀ z, DifferentiableAt ℝ η (Y z)
  fixed : ∀ z, ∀ᶠ s in 𝓝 (0 : ℝ), η (FromGraph.line (Y z) (e t) s) = η (Y z)
  cutoff : ∀ z, center.indicator (fun _ => (1 : ℝ)) z ≤ χ z ^ 2
  slope : ∀ z, center.indicator (fun _ => (1 : ℝ)) z ≤ χ z ^ 2 *
    (directional e a η (Y z) / ν)

namespace MultiplierSetup
variable (g : MultiplierSetup f center e t a q b S η χ (X τ) ν)

def data (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) : MultiplierData f center χ where
  jet z := (h z).multiplierJet (g.lift z) (g.regular z) ν
  cutoff := g.cutoff
  normal := g.slope

omit [TopologicalSpace Ω] in
theorem links (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (hν : 0 < ν) (z : Ω) :
    LowLink e t a y b q r S η (X τ z) ν ((g.data h).points e t a y b q r (X τ) z) :=
  (h z).multiplier_link (g.lift z) (g.regular z) ν hν (g.fixed z) rfl rfl

end MultiplierSetup

end
end Cusp.StripNorm
