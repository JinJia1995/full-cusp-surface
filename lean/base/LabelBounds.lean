import LabelSetup
import DriftWindow
import MatrixWindow
import PairLift

/-!
# A single coefficient bound for the two lower order equations

The choice of L precedes that of ν and δ. The derivative of the
multiplier occurs only after division by ν.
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
variable [FiniteDimensional ℝ E] {D₀ width : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

omit [BorelSpace Ω] [IsFiniteMeasure m] [FiniteDimensional ℝ E] in
set_option maxHeartbeats 1300000 in
theorem label_bounds (p : NormalRows.Region b K W) (radius : ℝ)
    (hy : ∀ i, y i ≠ t) (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ τ ∈ Icc t₀ t₁,
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ 1 →
      ∀ {R ε : ℝ} (k : Costs d N c R ε (testedCost M H))
        {π : D →L[ℝ] ℝ} {a₀ : ℝ} {lab : Ω → ℝ} {η : D → ℝ},
        LabelWeight e t a π a₀ k.ν k.δ η →
        (∀ z, MetricLift b S f (q (X τ z))) →
        (∀ z, π (X τ z) - a₀ = lab z) →
        (∀ z, |lab z| ≤ k.δ → χ z = 1) →
        (∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) →
        (∀ z, (b.model (q (X τ z))).L (b.coeff (q (X τ z))).R ≤ -k.c₀) →
        LowerConditions {z | |lab z| ≤ k.δ} d N e t a y X q r φ b S η χ l U A U₀ f k L τ := by
  obtain ⟨P,hP,hd⟩ := w.drift_window p radius hy hj hw seg
  obtain ⟨D₁,_,hm⟩ := w.matrix_window p.compact radius
  refine ⟨max P D₁,hP.trans (le_max_left _ _),?_⟩
  intro τ ht hz hf R ε k π a₀ lab η hw₁ hl hxy hχ hp hcomp
  have g := hw₁.setup (X := X) (τ := τ) hl hxy hχ
  exact ⟨hp,g,hcomp,fun z => hd τ ht hz hf z _ (le_max_left _ _),
    fun z => hm τ ht hz hp g z (hw₁.scaled _) (hw₁.slope _) (le_max_right _ _)⟩

end Window
end
end Cusp.StripNorm
