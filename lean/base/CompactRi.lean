import ColumnBridge

/-!
# Uniform bounds for the slope derivatives of the polarization

The spacing column contains a sum of the slope derivatives Rᵢ. Bound
their squared array norm on the same compact coefficient set used for
the other columns. The constant can be enlarged without changing the
lower bound on the normal map.
-/

namespace Cusp.StripNorm

open MeasureTheory Slice Frame Equivalence

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω]

theorem ColumnSlice.enlarge {J : Ω → ℝ} {c : Ω → Column.Coeff ι E} {a K M : ℝ}
    (h : ColumnSlice J c a K) (hk : K ≤ M) : ColumnSlice J c a M := by
  refine ⟨h.one.trans hk, h.positive, h.spacing, h.M, h.C, h.R, h.V, ?_,
    h.lower, h.unit, h.fixed⟩
  intro z
  have b := h.bounds z
  exact ⟨b.one.trans hk, b.normal.trans hk, b.transverse.trans hk, b.recover.trans hk,
    b.projection.trans hk, b.label.trans hk, b.polar.trans hk, b.slope.trans hk, b.scaled.trans hk⟩

variable {κ D T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}
  {K U : Set (Q ι E)} {B : Finset (List κ)} {L C D₀ : ℝ}
  [DecidableEq ι] [FiniteDimensional ℝ E] {b : Normal.Symbols ι E}
  {a : κ} {y : ι → κ} {l : D →L[ℝ] ℝ} {r₀ : T → D → E} {A : E → E →L[ℝ] E} {U₀ : E}

/-- Differentiate the normalization on the primitive symbol domain.
The resulting label condition holds on every chart slice. -/
theorem Setup.ri_slices (h : Setup m P d N e t X q r (fun s => φ s - ψ s) K B L C D₀)
    (p : NormalRows.Region b K U)
    (hc : ∀ s z, FromGraph.ChartData e t a y b (q s) (r s) (φ s) l (r₀ s) A U₀ (X s z)) :
    ∃ δ M : ℝ, 0 < δ ∧ 1 ≤ M ∧ ∀ s, ColumnSlice (P.J s) (onSlice b q X s) δ M ∧
      (∀ z, (∑ i, ‖(onSlice b q X s z).Ri i‖ ^ 2) ≤ M) ∧
      (∀ z i, (onSlice b q X s z).ℓ ((onSlice b q X s z).Ri i) = 0) ∧
      (∀ i, Continuous (fun z => (onSlice b q X s z).Ri i)) := by
  obtain ⟨δ, M, hδ, hM, hs⟩ := h.column_slices p hc
  have hr : ContinuousOn (fun w => ∑ i, ‖(b.coeff w).Ri i‖ ^ 2) K :=
    continuousOn_finset_sum _ fun i _ => fun w hw =>
      (((p.smooth w (p.inside hw)).smooth.Ri i).continuousAt.norm.pow 2).continuousWithinAt
  obtain ⟨R,hR⟩ := p.compact.bddAbove_image hr
  refine ⟨δ, max M R, hδ, hM.trans (le_max_left _ _), fun s => ?_⟩
  have hreg (z : Ω) := p.smooth _ (p.inside (h.here s z))
  refine ⟨(hs s).enlarge (le_max_left _ _), fun z =>
    (hR ⟨_, h.here s z, rfl⟩).trans (le_max_right _ _),
    fun z i => (hreg z).label_Ri (hc s z).normalized i, fun i => ?_⟩
  have ht := (h.field s).continuous.comp (h.energy.chart s)
  apply continuous_iff_continuousAt.mpr
  intro z
  have hv := ((hreg z).smooth.Ri i).continuousAt.comp (x := z) ht.continuousAt
  exact hv

end Cusp.StripNorm
