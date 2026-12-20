import FiberTrace
import LevelFamily
import EntryChart

/-!
# The physical derivative multiplied by the spacing

Differentiating the physical state in the label direction produces
exactly one factor of the spacing. We estimate the derivative of the
graph state by adding the error in the low norm to the derivative of
the reference on the compact time strip.
-/
namespace Cusp.StripNorm
open Set Filter Frame Chain FromGraph Normal Strip SimpleWave
open scoped ContDiff
noncomputable section

variable {ι : Type} {κ D E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {r : D → Q ι E}
  {θ l : D →L[ℝ] ℝ} {A : E → E →L[ℝ] E} {U₀ : E} {period : ι → D}

/-- The norm of the label derivative of the state is the physical
derivative norm times the positive spacing. -/
theorem AtPoint.label_product {q : D → Q ι E} {φ : D → ℝ} {U : D → E} {x : D}
    (h : AtPoint e t a y b q r φ l U A U₀ S x) :
    (q x).2.1.1 * ‖directional e a U (graphMap e a l φ x)‖ = ‖(mixed e [a] q x).1‖ := by
  have he := entry_pull a ((contDiff_infty_iff_fderiv.mp h.position).1 x)
    h.chart.physical.solution.self_of_nhds.1 h.chart.physical.pull
  have hφ : directional e a φ x = (q x).2.1.1 := h.chart.phi_a.eq_of_nhds
  rw [hφ,h.chart.physical.label,sub_smul,one_smul,add_sub_cancel] at he
  have hp : (mixed e [a] q x).1 = directional e a (fun z => (q z).1) x :=
    (ValuePair.project e [a] h.graph (ContinuousLinearMap.fst ℝ E (Geometry ι × State ι E)) x).symm
  rw [hp,he,norm_smul,Real.norm_eq_abs,abs_of_pos h.positive]

variable [Fintype κ] [DecidableEq κ] {n : ℕ} {lo up : Point n}
  {R t₀ T Tmax δ : ℝ} {ψ : D → ℝ} {ax : Axes e t a y θ l lo up R}

set_option maxHeartbeats 1600000 in
theorem Realizes.label_gradient
    {h : ∀ v : Ico t₀ (min T Tmax), SliceData e t a y b S ax.point r θ l A U₀ period t₀ v}
    {g : Ico t₀ (min T Tmax) → GraphInterval e t a y b S ax.point r l A U₀ period t₀ Tmax}
    {F : Ico t₀ (min T Tmax) → D → E}
    (ok : ∀ v, Realizes (h v) (g v)) (align : ∀ v, (h v).u = F v)
    (hψ : ContDiff ℝ ∞ ψ) (low : ∀ v, (g v).low (n+1) ψ v ≤ δ) :
    ∃ B : ℝ, 0 < B ∧ ∀ v z, graphJ (g v).q ax.point v z *
      ‖directional e a (F v) (graphMap e a l (g v).φ (ax.point v z))‖ ≤ B := by
  by_cases live : Nonempty (Ico t₀ (min T Tmax))
  · obtain ⟨v₀⟩ := live
    have hr := ((g v₀).initial (Classical.choice ax.nonempty)).ref
    have hc : ContinuousOn (mixed e [a] r ∘ Function.uncurry ax.point)
        (Icc t₀ Tmax ×ˢ (univ : Set (Icc lo up))) :=
      ((Composition.smooth e [a] hr).continuous.comp ax.continuous).continuousOn
    obtain ⟨M,hM⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
    refine ⟨max 1 (δ + M),lt_max_of_lt_left zero_lt_one,?_⟩
    intro v z
    have hv : (v : ℝ) ∈ Icc t₀ (g v).stop := ⟨v.property.1,(ok v).stop.ge⟩
    have hq := (g v).eqn v hv z
    have ref : ‖mixed e [a] r (ax.point v z)‖ ≤ M :=
      hM ((v : ℝ),z) ⟨⟨v.property.1,(lt_min_iff.mp v.property.2).2.le⟩,mem_univ _⟩
    have hz : l (ax.point v z) ∈ Icc (-R) R := by
      rw [(ax.at_point v z).2]
      exact ax.label_mem z
    have err := (g v).fiber_mixed_le hψ (low v) z [a] (by simp) hz
    rw [ax.labelLine_self,mixed_sub e [a] hq.graph hr,Pi.sub_apply] at err
    have diff : ‖mixed e [a] (g v).q (ax.point v z) - mixed e [a] r (ax.point v z)‖ ≤ δ :=
      (norm_fst_le _).trans err
    have bound := (norm_add_le _ _).trans (add_le_add diff ref)
    rw [sub_add_cancel] at bound
    rw [← align v,← (ok v).physical,graphJ,hq.label_product]
    exact (norm_fst_le _).trans (bound.trans (le_max_right _ _))
  · exact ⟨1,zero_lt_one,fun v => (live ⟨v⟩).elim⟩

end
end Cusp.StripNorm
