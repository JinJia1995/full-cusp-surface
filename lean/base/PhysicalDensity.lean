import SlabDensity
import ChartSmooth
import UniformTest

/-!
# The time dependent density of a commuted physical graph

All orders use the same two fields, cutoff and multiplier. The
density is differentiated on the time lines of these fields. We
also identify this derivative on the line through each graph point,
as required by the flux calculations.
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

structure ChartPatch (e : κ → D) (t : κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ) (t₀ t₁ : ℝ) : Prop where
  order : t₀ ≤ t₁
  chart : Continuous (Function.uncurry X)
  velocity : ∀ τ ∈ Ico t₀ t₁, ∀ z, HasDerivAt (fun s => X s z) (e t) τ
  cutoff : Continuous χ
  graph : ContDiff ℝ ∞ q
  ref : ContDiff ℝ ∞ r
  position : ContDiff ℝ ∞ (φ - ψ)
  norm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)
  coeff : ∀ τ ∈ Icc t₀ t₁, ∀ z, b.RegularAt (q (X τ z))
  metric : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 S (q (X τ z))
  multiplier : ∀ τ ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X τ z)
  positive : ∀ τ ∈ Icc t₀ t₁, ∀ z, 0 < (q (X τ z)).2.1.1

namespace ChartPatch
variable (w : ChartPatch e t X q r φ ψ b S η χ t₀ t₁)
include w

theorem smooth (N : ℕ) (α : List κ) (τ : ℝ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) :
    ContDiffAt ℝ 1 (chartSquare N e q r φ ψ b S η α) (X τ z) :=
  chart_smooth N e α w.graph (w.graph.sub w.ref) w.position (w.coeff τ ht z)
    (w.metric τ ht z) (w.multiplier τ ht z) (w.positive τ ht z).ne' w.norm

def word (N : ℕ) (α : List κ) : Spatial.Density Ω t₀ t₁ :=
  Spatial.Density.ofChart w.order w.chart w.velocity (w.smooth N α) w.cutoff

theorem value (N : ℕ) (α : List κ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) :
    (w.word N α).val τ z = χ z ^ 2 * chartSquare N e q r φ ψ b S η α (X τ z) :=
  Spatial.Density.ofChart_val w.order w.chart w.velocity (w.smooth N α) w.cutoff ht z

theorem rate (N : ℕ) (α : List κ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) :
    (w.word N α).rate τ z = χ z ^ 2 * directional e t (chartSquare N e q r φ ψ b S η α) (X τ z) :=
  Spatial.Density.ofChart_rate w.order w.chart w.velocity (w.smooth N α) w.cutoff ht z

theorem on_line (N : ℕ) (α : List κ) (ht : τ ∈ Icc t₀ t₁) (z : Ω) :
    (w.word N α).rate τ z = χ z ^ 2 *
      deriv (chartSquare N e q r φ ψ b S η α ∘ FromGraph.line (X τ z) (e t)) 0 := by
  rw [w.rate N α ht z, (FromGraph.along e t ((w.smooth N α τ ht z).differentiableAt
    (by norm_num))).deriv]
  rfl

/-- Changing the extension used at the endpoints of a shorter
interval changes neither the value nor the rate on that interval. -/
theorem agree {v : ℝ} (w' : ChartPatch e t X q r φ ψ b S η χ t₀ v)
    (N : ℕ) (α : List κ) (ht : τ ∈ Icc t₀ t₁) (ht' : τ ∈ Icc t₀ v) (z : Ω) :
    (w.word N α).val τ z = (w'.word N α).val τ z ∧
    (w.word N α).rate τ z = (w'.word N α).rate τ z := by
  rw [w.value N α ht z, w'.value N α ht' z, w.rate N α ht z, w'.rate N α ht' z]
  exact ⟨rfl,rfl⟩

end ChartPatch
end
end Cusp.StripNorm
