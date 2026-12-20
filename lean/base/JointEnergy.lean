import PhysicalDensity
import OrderBalance
import PrefixSlice
import EntryCollar

/-!
# Comparing all prefixes on a fixed graph

The interval data specify only the regular chart, its coefficient
neighborhood and the spatial embedding. There is no energy comparison
in these data. For each regular prefix the family below supplies both
comparison inequalities, positivity and the entrance estimate.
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

structure Window (m : Measure Ω) (μ : ℝ → ℝ) (J : ℝ → Ω → ℝ)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (X : ℝ → Ω → D)
    (q r : D → Q ι E) (φ ψ : D → ℝ) (b : Normal.Symbols ι E)
    (S : Q ι E → LocalEnergy.Form E) (η : D → ℝ) (χ : Ω → ℝ)
    (l : D →L[ℝ] ℝ) (U : D → E) (A : E → E →L[ℝ] E) (U₀ : E)
    (B : Finset (List κ)) (C t₀ t₁ : ℝ) (K : Set (Q ι E)) (M H : ℝ) : Prop where
  slab : Slab m μ J d N e t X (q - r) (φ - ψ) B C t₀ t₁
  test : UniformTest b S K M H
  cutoff : Continuous χ
  range : ∀ z, 0 ≤ χ z ∧ χ z ≤ 1
  ref : ContDiff ℝ ∞ r
  norm : ContDiff ℝ 1 (fun v : E => ‖v‖ ^ 2)
  metric : ∀ w ∈ K, ContDiffAt ℝ 1 S w
  multiplier : ∀ s ∈ Icc t₀ t₁, ∀ z, ContDiffAt ℝ 1 η (X s z)
  small : ∀ s ∈ Icc t₀ t₁, ∀ z, η (X s z) ^ 2 * M * H ^ 2 ≤ 1 / 4
  here : ∀ s ∈ Icc t₀ t₁, ∀ z, q (X s z) ∈ K
  spacing : ∀ s ∈ Icc t₀ t₁, ∀ z, (q (X s z)).2.1.1 = J s z
  physical : ∀ s ∈ Icc t₀ t₁, ∀ z,
    FromGraph.ChartData e t a y b q r φ l U A U₀ (X s z)

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω]
  [Fintype κ] [DecidableEq κ] in
theorem graph : ContDiff ℝ ∞ q := by
  have h : ContDiff ℝ ∞ (q - r + r) := w.slab.field.add w.ref
  rwa [sub_add_cancel] at h

def patch (hv : v ∈ Icc t₀ t₁) : ChartPatch e t X q r φ ψ b S η χ t₀ v where
  order := hv.1
  chart := w.slab.chart
  velocity s hs := w.slab.velocity s ⟨hs.1,hs.2.le.trans hv.2⟩
  cutoff := w.cutoff
  graph := w.graph
  ref := w.ref
  position := w.slab.position
  norm := w.norm
  coeff s hs z := w.test.regular _ (w.here s ⟨hs.1,hs.2.trans hv.2⟩ z)
  metric s hs z := w.metric _ (w.here s ⟨hs.1,hs.2.trans hv.2⟩ z)
  multiplier s hs := w.multiplier s ⟨hs.1,hs.2.trans hv.2⟩
  positive s hs z := by
    have hv' : s ∈ Icc t₀ t₁ := ⟨hs.1,hs.2.trans hv.2⟩
    rw [w.spacing s hv' z]
    exact w.slab.jpos s hv' z

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω]
  [Fintype κ] [DecidableEq κ] in
theorem point (s : ℝ) (hs : s ∈ Icc t₀ t₁) (α : List κ) (z : Ω) :
    Compare (testedCost M H) (chartSquare N e q r φ ψ b S η α (X s z))
      (density N α.length (J s z) (mixed e α (q - r) (X s z)) (mixed e α (φ - ψ) (X s z))) := by
  rw [← w.spacing s hs z]
  exact w.test.compare N α _ _ (w.physical s hs z) w.graph w.ref (w.here s hs z)
    (by rw [w.spacing s hs z]; exact w.slab.jpos s hs z)
    (by rw [w.spacing s hs z]; exact w.slab.upper s hs z) (w.small s hs z)

def matched (hv : v ∈ Icc t₀ t₁)
    (tmp : ∀ s ∈ Icc t₀ v, stripSize m μ J d N e t X (q - r) (φ - ψ) s ≤ 1 ∧
      envelope d e (join (q - r) (φ - ψ)) X s ≤ radius)
    (hinit : stripSize m μ J d N e t X (q - r) (φ - ψ) t₀ ^ 2 ≤ ε ^ 2)
    (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hoff : ∀ z, z ∉ left ∪ right → χ z = 1)
    (hj : 0 < j) (hl : ∀ s ∈ Icc t₀ t₁, ∀ z ∈ left ∪ right, j ≤ J s z)
    (he : ∀ s ∈ Icc t₀ t₁, (1 + 1/j) *
      ((∫ z in left, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m) +
        (∫ z in right, plain N e X (fun _ => q - r) (fun _ => φ - ψ) s z ∂m)) ≤ ε ^ 2) :
    Matched m μ (stripSize m μ J d N e t X (q - r) (φ - ψ)) d N t ((w.patch hv).word N) (testedCost M H) ε := by
  let P := w.slab.prefixFamily hv tmp
  have E := w.slab.prefix_energy hv tmp
  let T (s : ℝ) (α : List κ) (z : Ω) := chartSquare N e q r φ ψ b S η α (X s z)
  have pair (s : Icc t₀ v) (α : List κ) (_ : α.length ≤ N) (z : Ω) :
      Compare (testedCost M H) (T s α z)
        (term P N e (fun s => X s) (fun _ => q - r) (fun _ => φ - ψ) α s z) :=
    w.point s ⟨s.property.1,s.property.2.trans hv.2⟩ α z
  have val (s : Icc t₀ v) (α : List κ) (z : Ω) :
      ((w.patch hv).word N α).val s z = χ z ^ 2 * T s α z :=
    (w.patch hv).value N α s.property z
  have split (s : Icc t₀ v) := split_orders P d N t s
    (fun α _ => val s α) (fun α _ => val s α)
  refine ⟨w.test.one,?_,?_,hinit,?_⟩
  · intro τ ht α hα z
    rw [val ⟨τ,ht⟩ α z]
    refine mul_nonneg (sq_nonneg _) (le_of_mul_le_mul_left ?_
      (zero_lt_one.trans_le w.test.one))
    rw [mul_zero]
    exact (Energy.term_pos _ z).trans (pair ⟨τ,ht⟩ α hα z).reverse
  · intro τ ht
    exact E.cover_upper ⟨τ,ht⟩ w.test.one w.range (pair _) (split _) μ rfl
  · intro τ ht
    have hs : τ ∈ Icc t₀ t₁ := ⟨ht.1,ht.2.trans hv.2⟩
    have ho := E.collars ⟨τ,ht⟩ hL hR hj (hl τ hs) (he τ hs)
    exact E.cover ⟨τ,ht⟩ w.test.one w.cutoff w.range (pair _) (split _)
      (E.collar ⟨τ,ht⟩ w.cutoff hL hR hoff ho)

end Window
end
end Cusp.StripNorm
