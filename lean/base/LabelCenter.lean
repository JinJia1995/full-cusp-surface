import LabelBounds
import CompressionRange
import InteriorMargin
import ReferenceFall

/-!
# Transferring the reference compression to the perturbed chart

Both signs come from the same reference rate. The derivative of the
actual spacing is compared directly with the time derivative of the
reference spacing. The coefficient in the lower balance is compared
by uniform continuity on the coefficient region.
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
set_option maxHeartbeats 1500000 in
theorem label_center
    (p : NormalRows.Region b K W) (radius : ℝ) (hc : 0 < c)
    (inside : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ interior K)
    (href : ∀ τ ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hplane : ∀ s ∈ Icc t₀ t₁, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (lift : ∀ u ∈ interior K, MetricLift b S f u)
    (hy : ∀ i, y i ≠ t) (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z')) :
    ∃ L r₀ : ℝ, 0 ≤ L ∧ 0 < r₀ ∧ ∀ τ ∈ Icc t₀ t₁,
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ min radius r₀ → stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ 1 →
      ∀ {R ε : ℝ} (k : Costs d N c R ε (testedCost M H))
        {π : D →L[ℝ] ℝ} {a₀ : ℝ} {lab : Ω → ℝ} {η : D → ℝ},
        k.c₀ = c/2 → LabelWeight e t a π a₀ k.ν k.δ η →
        (∀ z, π (X τ z) - a₀ = lab z) →
        (∀ z, |lab z| ≤ k.δ → χ z = 1) →
        (∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) →
        LowerConditions {z | |lab z| ≤ k.δ} d N e t a y X q r φ b S η χ l U A U₀ f k L τ := by
  have there (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : Ω) := interior_subset (inside s hs z)
  have hr (s : ℝ) (hs : s ∈ Icc t₀ t₁) (z : Ω) :
      (b.model (r (X s z))).L (b.coeff (r (X s z))).R ≤ -(2*(c/2)) := by
    rw [← w.reference_rate_eq there href s hs z]
    obtain ⟨hu,_⟩ := hplane s hs z
    linarith only [hu,hc]
  obtain ⟨r₁,h₁,hcomp⟩ := w.compression_window p (half_pos hc) there hr
  obtain ⟨r₂,h₂,hin⟩ := w.interior_margin inside
  obtain ⟨L,hL,hb⟩ := w.label_bounds (c := c) (f := f) p radius hy hj hw seg
  refine ⟨L,min r₁ r₂,hL,lt_min h₁ h₂,?_⟩
  intro τ ht hz hf R ε k π a₀ lab η hc₀ hη hxy hχ hp
  obtain ⟨hz₀,hz₁⟩ := le_min_iff.mp hz
  obtain ⟨hz₂,hz₃⟩ := le_min_iff.mp hz₁
  refine hb τ ht hz₀ hf k hη (fun z => lift _ (hin τ ht hz₃ z)) hxy hχ hp ?_
  rw [hc₀]
  exact hcomp le_rfl τ ht hz₂

end Window
end
end Cusp.StripNorm
