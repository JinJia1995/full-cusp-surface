import OnGraphMoment

/-!
# Continuity of the columns in the highest order source pairings

All the columns use the same commuted difference. Only the corrected
transverse columns involve division. For those, pointwise positivity
of the spacing on the chosen slice is sufficient.
-/

namespace Cusp.StripNorm.Window

open MeasureTheory Chain Frame Set
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {χ : Ω → ℝ}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ : ℝ} {B : Finset (List κ)} {d N : ℕ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

theorem remaining_columns (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z)) (α : List κ) :
    let j := fun z => (h z).jet ψ α (χ z) (Frozen.rows e t a y b q r (X τ z) α)
    Continuous (fun z => (j z).c.Z (j z).u) ∧
      (∀ i, Continuous (fun z => Corrected.B (j z).c (j z).u i)) ∧
      Continuous (fun z => (j z).dJ .t) ∧
      Continuous (fun z => Coupling.transverse (j z).c (j z).u) := by
  let c := fun z => b.coeff (q (X τ z))
  let u := fun z => mixed e α (q-r) (X τ z)
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hq := w.graph.continuous.comp hx
  have hu : Continuous u := (Composition.smooth e α w.slab.field).continuous.comp hx
  have hj : Continuous (fun z => (c z).J) := by
    rw [show (fun z => (c z).J) = J τ from funext (w.spacing τ ht)]
    exact w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hR : Continuous (fun z => (c z).R) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hr := (h z).regular.smooth.R.continuousAt.comp (x := z) hq.continuousAt
    exact hr
  have hC (i : ι) : Continuous (fun z => (c z).C i) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hc := ((h z).regular.smooth.transverse i).continuousAt.comp (x := z) hq.continuousAt
    exact hc
  have hk (i : ι) : Continuous (fun z => (column (u z)).k i) :=
    (continuous_apply i).comp hu.snd.fst.snd
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (u z)) i) :=
    ((continuous_apply i).comp hu.snd.snd.snd).sub ((hk i).smul hq.snd.snd.fst)
  refine ⟨graph_column_continuous e α hx w.graph w.ref (fun z => (h z).regular), ?_, ?_, ?_⟩
  · exact fun i => (hy i).sub (((hk i).div hj (fun z => (h z).positive.ne')).smul hR)
  · exact (Composition.smooth e [t] w.graph.snd.fst.fst).continuous.comp hx
  · exact continuous_finset_sum _ fun i _ => (hC i).clm_apply (hy i)

end
end Cusp.StripNorm.Window
