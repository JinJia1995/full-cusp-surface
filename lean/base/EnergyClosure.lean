import JointRates
import GraphSegment

/-!
# Simultaneous improvement on the full time interval

A regular prefix on which the temporary bounds hold is used only for
the source estimates. Comparison at the entrance and on both collars
is performed on the same graph. The conclusion has no temporary bound.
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
variable {T : Type*} [TopologicalSpace T] [CompactSpace T] [FiniteDimensional ℝ E]
  {f : Coercive.Family T E}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

set_option maxHeartbeats 600000 in
theorem close_from_sources (k : Costs d N c R ε (testedCost M H))
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (fall : ∀ τ ∈ Ico t₀ t₁, ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, ∀ z, -Jt τ z ≤ (1+1/20)*c)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z) (he₀ : 0 ≤ ε₀)
    (hi : ordinary m N e X (q - r) (φ - ψ) t₀ ≤ ε₀^2)
    (scale : (1+1/j₀) * ε₀^2 ≤ ε^2) (hs : ε^2 < 1)
    (hR₀ : 0 ≤ R) (hr : R ≤ 1/2) (h0 : 0 < radius)
    (hsmall : C * B.card * ε₀ + 2 * (C * B.card * R) / c ≤ radius / 2)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hj : 0 < j) (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (he : ∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ ε ^ 2)
    (hc₁ : MeasurableSet center) (gap : k.cM = f.cM)
    (bounds : ∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      ∀ τ ∈ Ico t₀ v, Nonempty (Estimates m center μ
        (stripSize m μ J d N e t X (q - r) (φ - ψ)) e t a y X q r φ ψ b S η χ l U A U₀ f k τ)) :
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius / 2 := by
  have h := w.bootstrap (center := center) k hab hc motion fall ratio hj₀ hli he₀ hi
    scale hs hR₀ hr h0 hsmall hL hR hoff hj hl he
  have improved : ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ C * B.card * ε₀ + 2 * (C * B.card * R) / c := by
    refine OnStrip.closes (h ?_)
    intro v hv tmp
    have incl (s : ℝ) (ht : s ∈ Icc t₀ v) : s ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.trans hv.2⟩
    exact ⟨(w.patch hv).rates hc₁ gap
      (fun s ht => (w.slab.pos s (incl s ⟨ht.1,ht.2.le⟩)).le)
      (fun s ht => w.spacing s (incl s ht))
      (fun s ht => motion.deriv s ⟨ht.1,ht.2.trans_le hv.2⟩)
      (fun τ ht => Classical.choice (bounds v hv tmp τ ht))⟩
  intro τ ht
  exact ⟨(improved τ ht).1,(improved τ ht).2.trans hsmall⟩

end Window
end
end Cusp.StripNorm
