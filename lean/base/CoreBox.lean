import LowerClosure
import BoxSetup

/-!
# A priori estimate on a rectangular period cell from the graph coefficients

Use the actual volume measure on the cell. The geometry of the box
and periodicity of the graph give both the integration rules and
the short segments for the square root estimate.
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
variable [CompactSpace T]

set_option maxHeartbeats 2200000 in
theorem close_box_from_coefficients
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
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
    (fall : ∀ τ ∈ Ico t₀ t₁, ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, ∀ z, -Jt τ z ≤ (1+1/20)*c)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z) (he₀ : 0 ≤ ε₀)
    (hi : ordinary (Cell.cellVolume lo up) N e X (q - r) (φ - ψ) t₀ ≤ ε₀^2)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z) :
    ∃ Γ : ℝ, 0 ≤ Γ ∧ ∀ {center : Set (Icc lo up)} {L jδ : ℝ} {η : D → ℝ},
    MeasurableSet center → 0 ≤ L → 0 < jδ →
    (∀ s ∈ Ico t₀ t₁, ∀ z, z ∉ center → jδ ≤ J s z) →
    (∀ s ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X s z)) →
    (∀ s ∈ Icc t₀ t₁, ∀ z, η (X s z) ^ 2 * M * H ^ 2 ≤ 1/4) →
    ∃ A₂ W₁ : ℝ, 0 ≤ A₂ ∧ 0 ≤ W₁ ∧ ∀ {R ε : ℝ} (k : Costs d N c R ε (testedCost M H)),
    A₂ ≤ k.A → (1+1/j₀) * ε₀^2 ≤ ε^2 → ε^2 < 1 → 0 ≤ R → R ≤ 1/2 → 0 < radius →
    C * B.card * ε₀ + 2 * (C * B.card * R) / c ≤ radius / 2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up)) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up))) ≤ ε ^ 2) →
    k.cM = f.cM → k.L = 2 * localCost ι M H P + CD →
    k.D₀ = LowTest.Point.errorConstant L H →
    2 * L * H ≤ k.A₀ → Γ ≤ k.G →
    volumeCost ι L H k.ν k.δ jδ 1 * testedCost M H + W₁ ≤ k.B →
    (∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize (Cell.cellVolume lo up) μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      ∀ τ ∈ Ico t₀ v, LowerConditions center d N e t a y X q r φ b S η χ l U A U₀ f k L τ) →
    ∀ τ ∈ Icc t₀ t₁, stripSize (Cell.cellVolume lo up) μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius / 2 := by
  letI : Nonempty (Icc lo up) := ⟨⟨lo, le_rfl, box.ordered⟩⟩
  obtain ⟨face, cut, hcut, off, law, periodic, seg⟩ := box.ready hw hl
  obtain ⟨Γ,hΓ,close⟩ := w.close_from_coefficients (f := f) hd hN p hv hradius there hta hy hp href hψ
    hD emb hj hw seg range ref₁ hab hc motion (fun τ ht _ => fall τ ht)
    (fun τ ht _ => ratio τ ht) hj₀ hli hL hR
    hoff hl cut hcut off law periodic
  refine ⟨Γ,hΓ,?_⟩
  intro center L jδ η hc₁ hcost hδ hex hη hsm
  obtain ⟨A₂,W₁,hA,hW,h⟩ := close le_rfl hc₁ hcost hδ (fun τ ht _ => hex τ ht) hη hsm
  refine ⟨A₂,W₁,hA,hW,?_⟩
  intro R ε k cost scale hs hR₀ hR₁ h0 hsmall he gap hf hD₁ ha hg hb bounds τ ht
  obtain ⟨hu,hz⟩ := h k he₀ hi cost scale hs hR₀ hR₁ h0 hsmall he gap hf hD₁ ha hg hb bounds τ ht
  exact ⟨hu,hz.trans hsmall⟩

end Window
end
end Cusp.StripNorm
