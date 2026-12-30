import MHDFourCusp.TiltedCartesianTraceWords
import MHDFourCusp.TiltedAugmentedTraceWords
import MHDFourCusp.TiltedDatumCutoff
import MHDFourCusp.TiltedCollarTraceWords

/-! Finish the datum estimate on a genuine old cut: use the labelled
energy in the pressure core and ordinary Cartesian derivatives in the
two collars, then multiply by a wide cutoff. The graph is unchanged
throughout the construction. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.Chain FullShear Set Filter
open PressureWord (Point Word jet)
open PressureRows (Chart db D)
open PressureWord.Ordinary (SmoothJetBound)
open PressureWord.Ordinary.CoreTrace (clockMap map clockMap_graph_position
  clockMap_event clockMap_smooth uniform_actual_trace_words)
open scoped ContDiff Topology

private abbrev es (j : Fin 3) : Space := Pi.single j 1

/-- Samples cover the central part of each cut. Their positive spacing
floor is used only to recover Cartesian coordinates, while the bound
on the raw physical state and position is supplied in the pulled chart. -/
structure RealCoreSamples (I K : Type) (R : I → Space → ℝ) (old : I → Divergence.Field)
    (m M : ℝ) where
  i : K → I
  q : K → Chart
  a : K → ℝ
  s : K → ℝ
  lapse : K → Point → ℝ
  labelPoint : K → Point
  phys : K → Space
  lapseSmooth : ∀ p, ContDiff ℝ ∞ (lapse p)
  lapseNormal : ∀ p y (t : ℝ), lapse p (y+t • db) = lapse p y
  lapseFlat : ∀ p, D db (lapse p) (labelPoint p) = 0
  smoothChart : ∀ p, PressureWord.Smooth (q p) (clockMap (a p) (lapse p) (labelPoint p))
  spacing : ∀ p, (q p).J (clockMap (a p) (lapse p) (labelPoint p)) ∈ Icc m M
  positionWords : SmoothJetBound labelPoint 6 (fun p => (q p).Φ ∘ clockMap (a p) (lapse p))
  stateWords : SmoothJetBound labelPoint 6 (fun p => (q p).U ∘ clockMap (a p) (lapse p))
  mapsTo : ∀ p, map ((q p).Φ ∘ clockMap (a p) (lapse p)) (labelPoint p) = event (s p) (phys p)
  oldField : ∀ p, (q p).u =ᶠ[𝓝 ((q p).graph (clockMap (a p) (lapse p) (labelPoint p)))] old (i p)
  height : ∀ p, R (i p) =ᶠ[𝓝 (phys p)] fun y => a p+s p*lapse p (event (s p) y)

theorem finite_budget_from_actual_core_and_collars {I K : Type} (old : I → Divergence.Field)
    (R : I → Space → ℝ) (c a b ρ H D₀ m M : ℝ)
    (ha : 0 < a) (hab : a < b) (hρ : 0 ≤ ρ) (hH : 0 ≤ H) (hD : 0 ≤ D₀) (hm : 0 < m)
    (hR : ∀ i, ContDiff ℝ ∞ (R i))
    (hflat : ∀ i x, a < |x 0-c| → grad (R i) x = 0)
    (hSlope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16)
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 → ‖mixed es α (R i) x‖ ≤ H)
    (core : RealCoreSamples I K R old m M)
    (exterior : I → Space → Prop)
    (outerReg : ∀ i x, exterior i x →
      ContDiffAt ℝ ∞ (old i) (graphEvent (R i) x) ∧
        ∀ β : Word, β.length ≤ 6 → ‖jet β (old i) (graphEvent (R i) x)‖ ≤ D₀)
    (cover : ∀ i x, |x 0-c| ≤ b →
      exterior i x ∨ ∃ p : K, core.i p = i ∧ core.phys p = x)
    (safe : ∀ i x, |x 0-c| ≤ b → old i (graphEvent (R i) x) ∈ Metric.closedBall rest ρ)
    (per : ∀ i (j : Fin 2) (x : Space), |x 0-c| ≤ b →
      old i (graphEvent (R i) (x+(2*Real.pi) • es j.succ)) = old i (graphEvent (R i) x)) :
    ∃ B ≥ (0:ℝ), ∃ g : I → Datum, ∀ i,
      ContDiff ℝ ∞ (g i) ∧ Periods (g i) ∧
      (∀ x, |x 0-c| ≤ a → g i x = old i (graphEvent (R i) x)) ∧
      Bound (Metric.closedBall rest ρ) B (R i) (g i) := by
  let raw : I → Datum := fun i => old i ∘ graphEvent (R i)
  let O : K → Datum := fun p y =>
    old (core.i p) (event (core.a p+core.s p*core.lapse p (event (core.s p) y)) y)
  obtain ⟨C,hC,hWords⟩ := uniform_actual_trace_words core.q core.a core.s core.lapse
    core.labelPoint core.phys (fun p => old (core.i p)) m M hm
    core.lapseSmooth core.lapseNormal core.lapseFlat core.smoothChart core.spacing
    core.positionWords core.stateWords core.mapsTo core.oldField
  obtain ⟨D,hD',hOuter⟩ := uniform_collar_trace_word (E := State) 6 H D₀ hH hD
  have hCoreEq (p : K) : raw (core.i p) =ᶠ[𝓝 (core.phys p)] O p := by
    filter_upwards [core.height p] with y hy
    change old (core.i p) (event (R (core.i p) y) y) = O p y
    rw [hy]
  have hCoreSmooth (p : K) : ContDiffAt ℝ ∞ (O p) (core.phys p) := by
    let κ := clockMap (core.a p) (core.lapse p)
    have hc := clockMap_graph_position (core.q p) (core.a p) (core.lapse p)
      (core.lapseNormal p) (core.labelPoint p)
    rw [core.mapsTo p] at hc
    have he : O p = old (core.i p) ∘ κ ∘ event (core.s p) := by
      funext y
      change O p y = old (core.i p) (clockMap (core.a p) (core.lapse p) (event (core.s p) y))
      rw [clockMap_event]
    have hOld := (core.smoothChart p).physical.congr_of_eventuallyEq (core.oldField p).symm
    change ContDiffAt ℝ ∞ (old (core.i p)) ((core.q p).graph (κ (core.labelPoint p))) at hOld
    change κ (event (core.s p) (core.phys p)) = _ at hc
    rw [← hc] at hOld
    have hs : ContDiff ℝ ∞ (event (core.s p)) :=
      contDiff_const.add (Cartesian.spatial 2).contDiff
    rw [he]
    exact (hOld.comp _ (clockMap_smooth (core.a p) (core.lapseSmooth p)).contDiffAt).comp _
      hs.contDiffAt
  have hRaw (i : I) (x : Space) (hx : |x 0-c| ≤ b) :
      ContDiffAt ℝ ∞ (raw i) x ∧
      ∀ α : List (Fin 3), α.length ≤ 6 →
        ‖mixed es α (raw i) x‖ ≤ max C D := by
    rcases cover i x hx with he|⟨p,rfl,rfl⟩
    · obtain ⟨hs,hJ⟩ := outerReg i x he
      exact ⟨hs.comp x (graphEvent_smoothAt (hR i).contDiffAt),fun α hα =>
        (hOuter (R i) (old i) x (hR i).contDiffAt hs
          (fun β h₀ hβ => heightWords i x β h₀ (hβ.trans (by decide))) hJ α hα).trans (le_max_right _ _)⟩
    · refine ⟨(hCoreSmooth p).congr_of_eventuallyEq (hCoreEq p),?_⟩
      intro α hα
      rw [(Germ.mixed_eventuallyEq es α (hCoreEq p)).self_of_nhds]
      exact (hWords p α hα).trans (le_max_left _ _)
  let P := max C D + ‖rest‖
  have hP : 0 ≤ P := add_nonneg (hC.trans (le_max_left _ _)) (norm_nonneg _)
  have hphys (i : I) (x : Space) (hx : |x 0-c| ≤ b) (α : List (Fin 3)) (hα : α.length ≤ 6) :
      ‖mixed es α (fun y => raw i y - rest) x‖ ≤ P := by
    change ‖mixed es α (raw i + fun _ => -rest) x‖ ≤ _
    rw [Reg.mixed_add_local es α (hRaw i x hx).1 contDiffAt_const]
    have hc : ‖mixed es α (fun _ : Space => -rest) x‖ ≤ ‖rest‖ := by
      cases α with
      | nil => change ‖-rest‖ ≤ ‖rest‖; simp
      | cons j β =>
        rw [mixed_cons]
        have hz : Chain.directional es j (fun _ : Space => -rest) = 0 := by
          funext y; simp [Chain.directional]
        rw [hz,Reg.mixed_zero]
        simpa using norm_nonneg rest
    exact (norm_add_le _ _).trans (add_le_add ((hRaw i x hx).2 α hα) hc)
  let A := ‖((Aug.coords (E := State) (W := SlopeState)).symm.toContinuousLinearMap)‖ *
    max P (‖embedSlope‖*H)
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg _) (hP.trans (le_max_left _ _))
  have hpS (i : I) (x : Space) (hx : |x 0-c| ≤ b) :
      ContDiffAt ℝ ∞ (fun y => profile (R i) (raw i) y - (Aug.pair rest 0 : Aux)) x := by
    have hG : ContDiffAt ℝ ∞ (profile (R i) (raw i)) x :=
      (Aug.coords (E := State) (W := SlopeState)).symm.contDiff.contDiffAt.comp x
        ((hRaw i x hx).1.prodMk (embedSlope.contDiff.contDiffAt.comp x (grad_smooth (hR i)).contDiffAt))
    exact hG.sub contDiffAt_const
  exact uniform_localized_trace_budget c a b ρ A ha hab hρ hA R raw hR hflat hSlope
    hpS (fun i x hx α hα => augmented_trace_word_le (hR i).contDiffAt (hRaw i x hx).1 P H
      hP hH (hphys i x hx) (fun β h₀ hb => heightWords i x β h₀ hb) α hα) safe per

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.finite_budget_from_actual_core_and_collars
