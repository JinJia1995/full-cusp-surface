import LabelBox

/-!
# The order threshold and the estimate near a plane wave

First fix the coefficient region, its metric, a first derivative bound
for the reference and the compression scale. The choice of N then
works for every regular window with these bounds. On any one such
window we choose the multiplier and then compare the entrance and
side sizes with their tolerances.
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


namespace UniformTest

set_option maxHeartbeats 1800000 in
theorem plane_box (u : UniformTest b S K M H)
    (p : NormalRows.Region b K W) (hv : Convex ℝ K)
    (hs : ∀ z ∈ K, ContDiffAt ℝ 1 S z)
    (hadj : ∀ u ∈ K, ∀ v w, S u ((b.coeff u).M v) w = S u v ((b.coeff u).M w))
    (t a : κ) (y : ι → κ) (hd : 2 ≤ d)
    (hc : 0 < c) (hB : 0 ≤ B₀) (hr : 0 < radius)
    (hradius : radius ≤ p.radius) (hrc : radius ≤ c/50) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ {n : ℕ} {lo up : Strip.Point n}
      {e : κ → D} {X : ℝ → (Icc lo up) → D} {χ : (Icc lo up) → ℝ}
      {q r : D → Q ι E} {φ ψ : D → ℝ}
      {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
      {t₀ t₁ : ℝ} {J Jt : ℝ → (Icc lo up) → ℝ} {μ : ℝ → ℝ}
      {B : Finset (List κ)} {C j j₀ D₀ width : ℝ} {left right : Set (Icc lo up)}
      (_window : Window (Cell.cellVolume lo up) μ J d N e t a y X q r φ ψ b S (fun _ => 0) χ l U A U₀ B C t₀ t₁ K M H)
    (_inside : ∀ s ∈ Icc t₀ t₁, ∀ z, r (X s z) ∈ interior K)
    (_hta : a ≠ t) (_hy : ∀ i, y i ≠ t)
    (_hp : ∀ τ ∈ Icc t₀ t₁, ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (_href : ∀ τ ∈ Icc t₀ t₁, ∀ z, Frozen.LabelReference e t a b r ψ (X τ z))
    (_hψ : ∀ τ ∈ Icc t₀ t₁, ∀ z i, mixed e [y i] ψ =ᶠ[𝓝 (X τ z)] fun u => (r u).2.1.2 i)
    (_hD : 0 ≤ D₀)
    (_emb : ∀ s ∈ Icc t₀ t₁, ∀ α : List κ, α.length + sob d ≤ N → ∀ z,
      ‖mixed e α (q-r) (X s z)‖ ≤ D₀ *
        ∑ β ∈ B, Exchange.size (Cell.cellVolume lo up) 1 (fun u => mixed e β (mixed e α (q-r)) (X s u)))
    (_hj : 0 < j) (_hw : 0 < width)
    (box : BoxSetup lo up J e t a y X q r χ left right t₀ t₁ j width)
    (_ref₁ : ∀ s ∈ Ico t₀ t₁, ∀ z i, ‖directional e i r (X s z)‖ ≤ B₀)
    (_hab : t₀ ≤ t₁)
    (_motion : Spacing.Slab J Jt μ t₀ t₁)
    (_hplane : ∀ s ∈ Icc t₀ t₁, ∀ z, let D := (mixed e [t] r (X s z)).2.1.1
      c + c/50 ≤ -D ∧ -D ≤ (1+1/20)*c - c/50)
    (_hj₀ : 0 < j₀) (_hli : ∀ z, j₀ ≤ J t₀ z)
    (_hL : MeasurableSet left) (_hR : MeasurableSet right)
    (_hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (_hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (π : D →L[ℝ] ℝ) (a₀ : ℝ)
    (_hπt : π (e t) = 0) (_hπo : ∀ s ∈ Icc t₀ t₁, π (box.origin s) = 0)
    (_hπL : ∀ u, π (box.L u) = u box.label)
    {rχ : ℝ} (_hrχ : 0 < rχ) (_hχ : ∀ z : Icc lo up, |z.val box.label - a₀| ≤ rχ → χ z = 1)
    (g : Icc lo up → ℝ) (_hg : Continuous g)
    (_hg₀ : ∀ z, 0 < |z.val box.label - a₀| → 0 < g z)
    (_hlim : ∀ s ∈ Ico t₀ t₁, ∀ z, g z ≤ (r (X s z)).2.1.1),
    ∃ ρ R ε₀ ε : ℝ, 0 < ρ ∧ ρ ≤ radius ∧ 0 < R ∧ R ≤ 1/2 ∧
    0 < ε₀ ∧ 0 < ε ∧ ∀ ξ : ℝ, 0 ≤ ξ → ξ ≤ 1 →
    ordinary (Cell.cellVolume lo up) N e X (q - r) (φ - ψ) t₀ ≤ (ξ*ε₀)^2 →
    (∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up)) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂(Cell.cellVolume lo up))) ≤ (ξ*ε) ^ 2) →
    ∀ τ ∈ Icc t₀ t₁, stripSize (Cell.cellVolume lo up) μ J d N e t X (q - r) (φ - ψ) τ ≤ ξ*R ∧
      envelope d e (join (q - r) (φ - ψ)) X τ ≤ ξ * (ρ / 2) := by
  obtain ⟨P,CD,range,_,n₀,choose⟩ := u.order_threshold p.compact hs t a y d
    (add_nonneg hr.le hB) hc
  refine ⟨max n₀ (16 * sob d),?_⟩
  intro N hn n lo up e X χ q r φ ψ l U A U₀ t₀ t₁ J Jt μ B C j j₀ D₀ width left right w
  intro inside hta hy hp href hψ hD emb hj hw box ref₁ hab motion hplane hj₀ hli hL hR hoff hl
  intro π a₀ hπt hπo hπL rχ hrχ hχ g hg hg₀ hlim
  obtain ⟨hn₀,hn₁⟩ := max_le_iff.mp hn
  have hN : 2 * s₀ d ≤ (N:ℝ) := by
    have hh : (16:ℝ) * (sob d : ℝ) ≤ N := by exact_mod_cast hn₁
    unfold s₀
    linarith only [hh]
  obtain ⟨ν,δ,η,_,hd₀,_,_,_,close⟩ := w.close_label_box hd hN p hv hradius inside hta hy
    hp href hψ hD emb hj hw box range ref₁ hab hc motion hplane hj₀ hli hL hR hoff hl
    (choose N hn₀).2 hr hrc hadj π a₀ hπt hπo hπL hrχ hχ
  let lab := fun z : Icc lo up => z.val box.label - a₀
  have hlab : Continuous lab :=
    ((continuous_apply box.label).comp continuous_subtype_val).sub continuous_const
  obtain ⟨jδ,hjδ,hsep⟩ := label_separation hlab hg hg₀ hd₀
  exact close jδ hjδ (exterior_reference hsep (fun s ht z =>
    sub_le_iff_le_add.mpr ((hlim s ht z).trans
      (le_add_of_nonneg_left (mul_nonneg zero_le_two hjδ.le)))))

end UniformTest
end
end Cusp.StripNorm
