import LabelClosure
import RegionFamily
import BoxSetup

/-!
# A multiplier and a family on the period cell

The coordinate functional reads the label from the chart and kills
the time direction. The normal family is obtained by restriction to
the compact coefficient region.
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
variable {n : ℕ} {lo up : Strip.Point n}
   {X : ℝ → (Icc lo up) → D} {χ : (Icc lo up) → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → (Icc lo up) → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set (Icc lo up)}
variable {Jt : ℝ → (Icc lo up) → ℝ} {ε₀ j₀ : ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}
variable [FiniteDimensional ℝ E] {D₀ width : ℝ}

namespace Window
variable (w : Window (Cell.cellVolume lo up) μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w

set_option maxHeartbeats 1800000 in
theorem close_label_box
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (inside : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ interior K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (href : ∀ τ ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ t₁, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size (Cell.cellVolume lo up) 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (box : BoxSetup lo up J e t a y X q r χ left right t₀ t₁ j width)
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (hplane : ∀ s ∈ Icc t₀ t₁, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (horder : 6/5 * s₀ d + (2 * localCost ι M H P + CD)/(2*c) + 1 < 3/20 * (N:ℝ))
    (hr : 0 < radius) (hrc : radius ≤ c/50)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (π : D →L[ℝ] ℝ) (a₀ : ℝ)
    (hπt : π (e t) = 0) (hπo : ∀ s ∈ Icc t₀ t₁, π (box.origin s) = 0)
    (hπL : ∀ u, π (box.L u) = u box.label)
    {rχ : ℝ} (hrχ : 0 < rχ) (hχ : ∀ z : Icc lo up, |z.val box.label - a₀| ≤ rχ → χ z = 1) :
    ∃ (ν δ : ℝ) (η : D → ℝ), 1 ≤ ν ∧ 0 < δ ∧ δ < rχ ∧
    LabelWeight e t a π a₀ ν δ η ∧ (∀ x, η x ^ 2 * M * H ^ 2 ≤ 1/4) ∧
    ∀ jδ : ℝ, 0 < jδ →
    (∀ τ ∈ Ico t₀ t₁, ∀ z, δ < |z.val box.label - a₀| → 2*jδ ≤ (r (X τ z)).2.1.1) →
    ∃ ρ R ε₀ ε : ℝ, 0 < ρ ∧ ρ ≤ radius ∧ 0 < R ∧ R ≤ 1/2 ∧
    0 < ε₀ ∧ 0 < ε ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary (Cell.cellVolume lo up) N e X (q - r) (φ - ψ) t₀ ≤ (ξ*ε₀)^2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up)) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up))) ≤ (ξ*ε) ^ 2) →
    ∀ τ ∈ Icc t₀ t₁, stripSize (Cell.cellVolume lo up) μ J d N e t X (q - r) (φ - ψ) τ ≤ ξ*R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ ξ * (ρ / 2) := by
  letI : Nonempty (Icc lo up) := ⟨⟨lo, le_rfl, box.ordered⟩⟩
  letI : CompactSpace K := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨f,lift⟩ := w.test.region_family p w.metric hadj
  obtain ⟨face,cut,hcut,off,law,periodic,seg⟩ := box.ready hw hl
  let lab := fun z : Icc lo up => z.val box.label - a₀
  have hπa : π (e a) = 1 := by
    rw [← box.normal, hπL]
    simp
  have hπ (τ : ℝ) (ht : τ ∈ Icc t₀ t₁) (z : Icc lo up) :
      π (X τ z) - a₀ = lab z := by
    rw [box.chart]
    simp only [map_add,hπo τ ht,hπL,zero_add,lab]
  have hlab : Continuous lab :=
    ((continuous_apply box.label).comp continuous_subtype_val).sub continuous_const
  exact w.close_with_label hd hN p hv hradius inside hta hy hp href hψ hD emb hj hw
    seg range ref₁ hab hc motion hplane hj₀ hli hL hR hoff hl cut hcut off law periodic
    horder hr hrc lift π a₀ lab hπt hπa hπ hlab hrχ hχ

end Window
end
end Cusp.StripNorm
