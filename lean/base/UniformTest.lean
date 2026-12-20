import TestedChart

/-!
# Choosing the column and form constants before the derivative order

The normal inverse is estimated at zero spacing. The bound for the
slope derivatives of the polarization and both bounds on the metric
are selected on the same compact set. The resulting constants require
no chart, time interval, derivative order or temporary energy bound.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}

structure UniformTest (b : Normal.Symbols ι E) (S : Q ι E → LocalEnergy.Form E)
    (K : Set (Q ι E)) (M H : ℝ) : Prop where
  major : 1 ≤ M
  metric : 1 ≤ H
  regular : ∀ z ∈ K, b.RegularAt z
  estimates : ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K, 0 ≤ (b.coeff z).J → (b.coeff z).J ≤ 1 →
    Bounds (b.coeff z) δ M ∧ Lower (b.coeff z) δ
  slopes : ∀ z ∈ K, (∑ i, ‖(b.coeff z).Ri i‖ ^ 2) ≤ M
  form : ∀ z ∈ K, ∀ v, Compare H (S z v v) (‖v‖ ^ 2)
  symm : ∀ z ∈ K, ∀ v w, S z v w = S z w v

theorem uniform_test [FiniteDimensional ℝ E] (p : NormalRows.Region b K W)
    (cs : ContinuousOn S K) (hp : ∀ x ∈ K, ∀ v, v ≠ 0 → 0 < S x v v)
    (hs : ∀ x ∈ K, ∀ v w, S x v w = S x w v) :
    ∃ M H : ℝ, UniformTest b S K M H := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp p.compact
  obtain ⟨H,hH,hform⟩ := form_compare (A := fun x : K => S x.val)
    (continuousOn_iff_continuous_restrict.mp cs) (fun x => hp x x.property)
  obtain ⟨δ,M,hδ,hM,hb⟩ := p.column_bounds
  have hr : ContinuousOn (fun z => ∑ i, ‖(b.coeff z).Ri i‖ ^ 2) K :=
    continuousOn_finset_sum _ fun i _ => fun z hz =>
      (((p.smooth z (p.inside hz)).smooth.Ri i).continuousAt.norm.pow 2).continuousWithinAt
  obtain ⟨R,hR⟩ := p.compact.bddAbove_image hr
  have hm : M ≤ max M R := le_max_left _ _
  refine ⟨max M R,H,hM.trans hm,hH,fun z hz => p.smooth z (p.inside hz),
    ⟨δ,hδ,?_⟩,fun z hz => (hR ⟨z,hz,rfl⟩).trans (le_max_right _ _),
    fun z hz => hform ⟨z,hz⟩,hs⟩
  intro z hz hj hi
  obtain ⟨h,hl⟩ := hb z hz hj hi
  exact ⟨⟨h.one.trans hm,h.normal.trans hm,h.transverse.trans hm,h.recover.trans hm,
    h.projection.trans hm,h.label.trans hm,h.polar.trans hm,h.slope.trans hm,h.scaled.trans hm⟩,hl⟩

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}

namespace UniformTest
variable (g : UniformTest b S K M H)
include g

theorem one : 1 ≤ testedCost M H := testedCost_one g.major g.metric

theorem compare (N : ℕ) (α : List κ) (p h : ℝ)
    (hc : FromGraph.ChartData e t a y b q r φ l U A U₀ x)
    (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r)
    (hk : q x ∈ K) (hj : 0 < (q x).2.1.1) (h1 : (q x).2.1.1 ≤ 1)
    (hm : h ^ 2 * M * H ^ 2 ≤ 1 / 4) :
    Compare (testedCost M H)
      (testedDensity N α.length (b.coeff (q x)) (S (q x)) h (mixed e α (q - r) x) p)
      (density N α.length (q x).2.1.1 (mixed e α (q - r) x) p) := by
  obtain ⟨δ,hδ,hh⟩ := g.estimates
  obtain ⟨hu,hl⟩ := hh _ hk hj.le h1
  obtain ⟨hv,hw⟩ := hc.columns hq hr hj.ne' α
  have hf := g.form _ hk
  exact tested_compare N α.length _ p hu hδ hl hj h1 hc.normalized.self_of_nhds
    ((hc.fixed hq hj.ne').self_of_nhds) hv hw ((g.regular _ hk).label_Ri hc.normalized)
    (g.slopes _ hk) hf (test_range_of_square hf (g.symm _ hk) (small_test hf hu.normal hm))

end UniformTest
end
end Cusp.StripNorm
