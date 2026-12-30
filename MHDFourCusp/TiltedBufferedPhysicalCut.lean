import MHDFourCusp.TiltedCoveredEnergyRestart
import MHDFourCusp.TiltedCoreRootMap

/-! Fill the physical normal interval separately at each transverse
coordinate of a tilted slice. The physical time need not be constant
across the slice. Tapering is allowed only in the two regular collars. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set FullBoundary
open PressureWord.Ordinary.CoreTrace (clockMap)
open PressureRows (Chart db)
open scoped ContDiff

def normalPoint (x : ℝ) (y : FullAtlas.Y 2) : Space := Fin.cases x y

theorem event_normalPoint (s x : ℝ) (y : FullAtlas.Y 2) :
    event s (normalPoint x y) = FullAtlas.event s x y := by
  funext j
  cases j with
  | none => simp [event, FullAtlas.event, FullAtlas.liftY, Divergence.dt, Cartesian.e,
      Cartesian.spatial]
  | some j => cases j using Fin.cases <;> simp [event, FullAtlas.event, FullAtlas.liftY,
      Divergence.dt, Cartesian.e, Cartesian.spatial, normalPoint]

theorem section_chart_graph (q : Chart) (a : ℝ) (g : Divergence.Point → ℝ)
    (s x : ℝ) (y : FullAtlas.Y 2)
    (hg : ∀ z (r : ℝ), g (z+r • db) = g z) :
    q.graph (clockMap a g (event s (normalPoint x y))) =
      event (a+s*g (event s (normalPoint 0 y)))
        (normalPoint (q.Φ (clockMap a g (event s (normalPoint x y)))) y) := by
  let z := event s (normalPoint x y)
  let X := q.Φ (clockMap a g z)
  have shift (r : ℝ) : event s (normalPoint r y) = event s (normalPoint 0 y) + r • db := by
    have hpt : normalPoint r y = normalPoint 0 y + r • (Pi.single 0 1 : Space) := by
      funext j
      cases j using Fin.cases <;> simp [normalPoint, Pi.single_apply]
    rw [hpt]
    simp [event, map_add, map_smul, Cartesian.spatial_single, db, Divergence.dx,
      add_assoc]
  have hlabel : PressureRows.label z = x := by
    rw [show z = FullAtlas.event s x y from event_normalPoint s x y]
    exact FullAtlas.long_event s x y
  have hpoint : z + (X-PressureRows.label z) • db = event s (normalPoint X y) := by
    rw [hlabel, show z = event s (normalPoint x y) from rfl, shift x, shift X, add_assoc,
      ← add_smul]
    ring_nf
  rw [← PressureWord.Ordinary.CoreTrace.clockMap_graph_position q a g hg]
  change clockMap a g (z + (X-PressureRows.label z) • db) = _
  rw [hpoint, PressureWord.Ordinary.CoreTrace.clockMap_event]
  rw [shift X, hg]

/-- A translated-clock chart covers the middle of a fixed physical
band and the old physical collars cover the rest. Neither the slope
of the pressure inverse nor a lower bound for the clock lapse is
needed in the intermediate-value argument. -/
theorem tilted_buffered_cut_cover {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    (q : Chart) (a s L U l r W ρ D₀ : ℝ) (g : Divergence.Point → ℝ)
    (R : Space → ℝ) (y : FullAtlas.Y 2)
    (hLU : L ≤ U)
    (hg : ∀ z (k : ℝ), g (z+k • db) = g z)
    (hflat : ∀ x, l+W < x → x < r-W →
      R (normalPoint x y) = a+s*g (event s (normalPoint 0 y)))
    (hΦ : ContinuousOn (fun v => q.Φ (clockMap a g (event s (normalPoint v y)))) (Icc L U))
    (hL : |q.Φ (clockMap a g (event s (normalPoint L y)))-l| ≤ W)
    (hU : |q.Φ (clockMap a g (event s (normalPoint U y)))-r| ≤ W)
    (hCore : ∀ v ∈ Icc L U, let p := q.graph (clockMap a g (event s (normalPoint v y)))
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ)
    (hCollar : ∀ x ∈ Icc (l-W) (r+W), (|x-l| ≤ W ∨ |x-r| ≤ W) →
      let p := event (R (normalPoint x y)) (normalPoint x y)
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧ ContDiffAt ℝ ∞ u.sol p ∧
        ∀ β : PressureWord.Word, β.length ≤ 6 → ‖PressureWord.jet β u.sol p‖ ≤ D₀) :
    ∀ x ∈ Icc (l-W) (r+W),
      let p := event (R (normalPoint x y)) (normalPoint x y)
      p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧
      ((ContDiffAt ℝ ∞ u.sol p ∧
        ∀ β : PressureWord.Word, β.length ≤ 6 → ‖PressureWord.jet β u.sol p‖ ≤ D₀) ∨
      ∃ v ∈ Icc L U,
        q.graph (clockMap a g (event s (normalPoint v y))) = p) := by
  intro x hx
  by_cases hcol : |x-l| ≤ W ∨ |x-r| ≤ W
  · obtain ⟨hd,hval,hs,hder⟩ := hCollar x hx hcol
    exact ⟨hd,hval,Or.inl ⟨hs,hder⟩⟩
  · have hl : l+W < x := by
      by_contra! hh
      exact hcol (Or.inl (abs_le.mpr ⟨by linarith only [hx.1],by linarith only [hh]⟩))
    have hr : x < r-W := by
      by_contra! hh
      exact hcol (Or.inr (abs_le.mpr ⟨by linarith only [hh],by linarith only [hx.2]⟩))
    let f := fun v => q.Φ (clockMap a g (event s (normalPoint v y)))
    have H : x ∈ Icc (f L) (f U) := ⟨(by dsimp [f]; linarith only [(abs_le.mp hL).2,hl]),
      (by dsimp [f]; linarith only [(abs_le.mp hU).1,hr])⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hLU hΦ H
    have hmatch := section_chart_graph q a g s v y hg
    rw [show q.Φ (clockMap a g (event s (normalPoint v y))) = x from he, ← hflat x hl hr] at hmatch
    have hd := hCore v hv
    rw [hmatch] at hd
    exact ⟨hd.1,hd.2,Or.inr ⟨v,hv,hmatch⟩⟩

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.tilted_buffered_cut_cover
