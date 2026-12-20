import PairClosure
import PrefixRates

/-!
# Simultaneous improvement from the graph estimates

Once the geometry is fixed, one constant works for every shorter
interval. The smallness condition in Costs uses the full upper
coefficient, including the cost of the state terms.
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
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
  {Lv Bf Br : ℝ}
include w
variable [CompactSpace T]

set_option maxHeartbeats 1100000 in
theorem close_from_graph
    (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (N : ℝ))
    (p : NormalRows.Region b K W) (hv : Convex ℝ K) (hradius : radius ≤ p.radius)
    (there : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ K)
    (hta : a ≠ t) (hy : ∀ i, y i ≠ t)
    (hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (hr : ∀ τ ∈ Icc t₀ t₁, ∀ z, ValueRate.Equations e t b r ψ (X τ z))
    (hψ : ∀ τ ∈ Icc t₀ t₁, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (hD : 0 ≤ D₀)
    (emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size m 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (hj : 0 < j) (hw : 0 < width)
    (seg : ∀ τ ∈ Icc t₀ t₁, ∀ z, J τ z < j → ∀ i, i ≠ t →
      ∀ u ∈ Icc (-width) width, ∃ z', SpacingMatch e i (fun v => (q v).2.1.1)
        (X τ z + u • e i) (X τ z'))
    (range : HighRange b S t a y K (radius + B₀) P CD)
    (ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (hab : t₀ ≤ t₁) (hc : 0 < c)
    (motion : Spacing.Slab J Jt μ t₀ t₁)
    (fall : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, Jt τ z ≤ -c)
    (ratio : ∀ τ ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X τ ≤ radius →
      ∀ z, -Jt τ z ≤ (1+1/20)*c)
    (hj₀ : 0 < j₀) (hli : ∀ z, j₀ ≤ J t₀ z)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (hc₁ : MeasurableSet center) (hcost : 0 ≤ L) (hδ : 0 < jδ)
    (hex : ∀ s ∈ Ico t₀ t₁, envelope d e (join (q - r) (φ - ψ)) X s ≤ radius →
      ∀ z, z ∉ center → jδ ≤ J s z) :
    ∃ A₁ : ℝ, 0 ≤ A₁ ∧ ∀ {R ε ε₀ : ℝ} (k : Costs d N c R ε (testedCost M H)),
    0 ≤ ε₀ → ordinary m N e X (q - r) (φ - ψ) t₀ ≤ ε₀^2 →
    (1+1/j₀) * ε₀^2 ≤ ε^2 → ε^2 < 1 → 0 ≤ R → R ≤ 1/2 → 0 < radius →
    C * B.card * ε₀ + 2 * (C * B.card * R) / c ≤ radius / 2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ ε ^ 2) →
    k.cM = f.cM → k.L = 2 * localCost ι M H P + CD →
    k.D₀ = LowTest.Point.errorConstant L H →
    (∀ v ∈ Icc t₀ t₁,
      (∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
        envelope d e (join (q - r) (φ - ψ)) X s ≤ radius) →
      ∀ τ ∈ Ico t₀ v, Nonempty (GraphSources m center μ J d N e t a y X q r φ ψ b S η χ l U A U₀ f k L jδ A₁ τ)) →
    ∀ τ ∈ Icc t₀ t₁, stripSize m μ J d N e t X (q - r) (φ - ψ) τ ≤ R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ C * B.card * ε₀ + 2 * (C * B.card * R) / c := by
  obtain ⟨A₁,hA,hu⟩ := w.reduce_to_graph (center := center) (f := f) (L := L) (jδ := jδ)
    hd hN p hv hradius there hta hy hp hr hψ hD emb hj hw seg range ref₁
  refine ⟨A₁,hA,?_⟩
  intro R ε ε₀ k he₀ hi scale hs hR₀ hR₁ h0 hsmall he gap hf hD₁ bounds
  refine w.close_on_prefixes k hab hc motion fall ratio hj₀ hli he₀ hi scale hs hR₀ hR₁ h0
    hsmall hL hR hoff hj hl he hc₁ gap range hf hD₁ hcost hδ hex ref₁ ?_
  intro v hv' tmp τ ht
  have ht' : τ ∈ Ico t₀ t₁ := ⟨ht.1,ht.2.trans_le hv'.2⟩
  have htmp := tmp τ ⟨ht.1,ht.2.le⟩
  exact hu k τ ht' htmp.1 htmp.2 (bounds v hv' tmp τ ht)

end Window
end
end Cusp.StripNorm
