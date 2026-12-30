import MHDFourCusp.TiltedFundamentalRestart

/-! Core samples are the actual labels of the positive pulled chart.
The physical cut needs no separate hypothesis saying its middle is
covered by those samples. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullBoundary Set Filter MeasureTheory
open PressureRows (Chart D db)
open PressureWord.Ordinary (Bound)
open PressureWord.Ordinary.CoreTrace (clockMap clockMap_smooth clockMap_event
  map uniform_actual_trace_words)
open PressureWord.Recovery.Product (pulledScaledDensity)
open PressureWord.Top (Cell)
open scoped ContDiff Topology

structure BufferedCoreSection {I : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) (B : PressureEnergy.Box)
    (R : I → Space → ℝ) (l r W ρ D₀ m M : ℝ) where
  q : I → Chart
  a : I → ℝ
  s : I → ℝ
  g : I → Divergence.Point → ℝ
  gSmooth : ∀ i, ContDiff ℝ ∞ (g i)
  gNormal : ∀ i z (h : ℝ), g i (z+h • db) = g i z
  gFlat : ∀ i (z : Cell B), D db (g i) (PressureEnergy.event (s i) z) = 0
  boxLo : ∀ j : Fin 2, B.lo j.succ = 0
  boxHi : ∀ j : Fin 2, B.hi j.succ = 2*Real.pi
  plateau : ∀ i x, l+W < x 0 → x 0 < r-W →
    R i x = a i+s i*g i (event (s i) x)
  chart : ∀ i (z : Cell B), PressureWord.Smooth (q i)
    (clockMap (a i) (g i) (PressureEnergy.event (s i) z))
  spacing : ∀ i (z : Cell B), (q i).J
    (clockMap (a i) (g i) (PressureEnergy.event (s i) z)) ∈ Icc m M
  reaches : ∀ i (z : Cell B),
    let p := (q i).graph (clockMap (a i) (g i) (PressureEnergy.event (s i) z))
    p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧ (q i).u =ᶠ[𝓝 p] u.sol
  left : ∀ i y, (∀ j : Fin 2, y j ∈ Icc 0 (2*Real.pi)) →
    |(q i).Φ (clockMap (a i) (g i) (event (s i) (normalPoint (B.lo 0) y)))-l| ≤ W
  right : ∀ i y, (∀ j : Fin 2, y j ∈ Icc 0 (2*Real.pi)) →
    |(q i).Φ (clockMap (a i) (g i) (event (s i) (normalPoint (B.hi 0) y)))-r| ≤ W
  collar : ∀ i X (y : FullAtlas.Y 2), X ∈ Icc (l-W) (r+W) →
    (∀ j, y j ∈ Icc 0 (2*Real.pi)) → (|X-l| ≤ W ∨ |X-r| ≤ W) →
    let p := graphEvent (R i) (normalPoint X y)
    p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧ ContDiffAt ℝ ∞ u.sol p ∧
      ∀ β : PressureWord.Word, β.length ≤ 6 → ‖PressureWord.jet β u.sol p‖ ≤ D₀

namespace BufferedCoreSection
variable {I : Type} {datum : Cauchy.Datum} {u : Development (Cauchy.problem Ω datum)}
  {B : PressureEnergy.Box} {R : I → Space → ℝ} {l r W ρ D₀ m M : ℝ}
  (G : BufferedCoreSection u B R l r W ρ D₀ m M)

def pulledPoint (i : I) (z : Cell B) := PressureEnergy.event (G.s i) z

def physicalX (i : I) (z : Cell B) : ℝ :=
  (G.q i).Φ (clockMap (G.a i) (G.g i) (G.pulledPoint i z))

def physicalSpace (i : I) (z : Cell B) : Space :=
  normalPoint (G.physicalX i z) (fun j => z.val j.succ)

abbrev CentralLabel := {p : I × Cell B // l+W < G.physicalX p.1 p.2 ∧
  G.physicalX p.1 p.2 < r-W}

private theorem event_as_pressure (s : ℝ) (z : Space) :
    PressureEnergy.event s z = event s z := rfl

private theorem event_normal_recover (s : ℝ) (z : Space) :
    PressureEnergy.event s z = event s (normalPoint (z 0) (fun j => z j.succ)) := by
  have he : normalPoint (z 0) (fun j => z j.succ) = z := by
    funext j
    cases j using Fin.cases <;> rfl
  rw [event_as_pressure,he]

theorem physical_graph (i : I) (z : Cell B) :
    (G.q i).graph (clockMap (G.a i) (G.g i) (G.pulledPoint i z)) =
        event (G.a i+G.s i*G.g i (event (G.s i) (G.physicalSpace i z))) (G.physicalSpace i z) := by
  let y := fun j : Fin 2 => z.val j.succ
  have hZ : G.pulledPoint i z = event (G.s i) (normalPoint (z.val 0) y) :=
    event_normal_recover _ _
  rw [hZ]
  have hh := section_chart_graph (G.q i) (G.a i) (G.g i) (G.s i) (z.val 0) y (G.gNormal i)
  have hshift (v : ℝ) :
      event (G.s i) (normalPoint v y) = event (G.s i) (normalPoint 0 y) + v • db := by
    have hpt : normalPoint v y = normalPoint 0 y + v • (Pi.single 0 1 : Space) := by
      funext j
      cases j using Fin.cases <;> simp [normalPoint, Pi.single_apply]
    rw [hpt]
    simp [event, map_add, map_smul, Cartesian.spatial_single, db, Divergence.dx, add_assoc]
  rw [← hZ] at hh
  rw [← hZ, hh]
  change event (G.a i+G.s i*G.g i (event (G.s i) (normalPoint 0 y))) (G.physicalSpace i z) = _
  rw [show G.physicalSpace i z = normalPoint (G.physicalX i z) y from rfl, hshift (G.physicalX i z),
    G.gNormal]

def coreGeometry : OldCoreGeometry I G.CentralLabel B R (fun _ => u.sol) m M where
  i := fun p => p.val.1
  q := fun p => G.q p.val.1
  a := fun p => G.a p.val.1
  s := fun p => G.s p.val.1
  lapse := fun p => G.g p.val.1
  y := fun p => p.val.2
  phys := fun p => G.physicalSpace p.val.1 p.val.2
  lapseSmooth := fun p => G.gSmooth p.val.1
  lapseNormal := fun p => G.gNormal p.val.1
  lapseFlat := fun p => G.gFlat p.val.1 p.val.2
  smoothChart := fun p => G.chart p.val.1 p.val.2
  spacing := fun p => G.spacing p.val.1 p.val.2
  oldField := fun p => (G.reaches p.val.1 p.val.2).2.2
  mapsTo := by
    intro p
    apply PressureWord.Ordinary.CoreTrace.pulled_core_sample_from_physical_root
      _ _ _ _ _ (G.gNormal p.val.1)
    · rw [event_as_pressure, clock_event]
    · exact G.physical_graph p.val.1 p.val.2
  height := by
    intro p
    let i := p.val.1
    let x := G.physicalSpace i p.val.2
    have h₁ : l+W < x 0 := p.property.1
    have h₂ : x 0 < r-W := p.property.2
    filter_upwards [(isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h₁,
      (isOpen_lt (continuous_apply 0) continuous_const).mem_nhds h₂] with y hy hy'
    exact G.plateau i y hy hy'

/-- The sample witness is obtained by the intermediate value theorem
on the actual pulled chart, not an extra surjectivity assumption. -/
theorem covers_fundamental (i : I) (X : ℝ) (y : FullAtlas.Y 2)
    (hX : X ∈ Icc (l-W) (r+W)) (hy : ∀ j, y j ∈ Icc 0 (2*Real.pi)) :
    let x := normalPoint X y
    let p := graphEvent (R i) x
    p ∈ u.dom ∧ u.sol p ∈ Metric.closedBall rest ρ ∧
      ((ContDiffAt ℝ ∞ u.sol p ∧ ∀ β : PressureWord.Word, β.length ≤ 6 →
        ‖PressureWord.jet β u.sol p‖ ≤ D₀) ∨
      ∃ k : G.CentralLabel, k.val.1 = i ∧ G.physicalSpace k.val.1 k.val.2 = x) := by
  let Z (x : ℝ) (hx : x ∈ Icc (B.lo 0) (B.hi 0)) : Cell B :=
    ⟨normalPoint x y,⟨fun j => Fin.cases hx.1 (fun k => (G.boxLo k).symm ▸ (hy k).1) j,
      fun j => Fin.cases hx.2 (fun k => (G.boxHi k).symm ▸ (hy k).2) j⟩⟩
  let f := fun x => (G.q i).Φ (clockMap (G.a i) (G.g i) (event (G.s i) (normalPoint x y)))
  have hf : ContinuousOn f (Icc (B.lo 0) (B.hi 0)) := by
    intro v hv
    have hS := (G.chart i (Z v hv)).graph.continuousAt
    have hc : Continuous (fun x => event (G.s i) (normalPoint x y)) := by
      simp only [event_normalPoint]
      exact FullAtlas.continuous_event continuous_const continuous_id continuous_const
    exact (ContinuousAt.comp (g := (G.q i).Φ)
      (f := fun x => clockMap (G.a i) (G.g i) (event (G.s i) (normalPoint x y))) hS
      (((clockMap_smooth (G.a i) (G.gSmooth i)).continuous.comp hc).continuousAt)).continuousWithinAt
  by_cases hcol : |X-l| ≤ W ∨ |X-r| ≤ W
  · obtain ⟨hd,hval,hs,hJ⟩ := G.collar i X y hX hy hcol
    exact ⟨hd,hval,Or.inl ⟨hs,hJ⟩⟩
  · have hl : l+W < X := by
      apply lt_of_not_ge
      intro hbad
      exact hcol (Or.inl (abs_le.mpr ⟨by linarith only [hX.1],by linarith only [hbad]⟩))
    have hr : X < r-W := by
      apply lt_of_not_ge
      intro hbad
      exact hcol (Or.inr (abs_le.mpr ⟨by linarith only [hbad],by linarith only [hX.2]⟩))
    have hL := abs_le.mp (G.left i y hy)
    have hU := abs_le.mp (G.right i y hy)
    have H : X ∈ Icc (f (B.lo 0)) (f (B.hi 0)) :=
      ⟨by dsimp [f]; linarith only [hL.2,hl],by dsimp [f]; linarith only [hU.1,hr]⟩
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc (B.sides 0) hf H
    let z := Z v hv
    have he' : G.physicalX i z = X := he
    have hx : G.physicalSpace i z = normalPoint X y := by
      unfold physicalSpace
      rw [he']
      rfl
    have hmatch := G.physical_graph i z
    rw [hx,← G.plateau i (normalPoint X y) hl hr] at hmatch
    have hh := G.reaches i z
    dsimp only [pulledPoint] at hmatch
    dsimp only at hh
    rw [hmatch] at hh
    exact ⟨hh.1,hh.2.1,Or.inr ⟨⟨(i,z),he'.symm ▸ hl,he'.symm ▸ hr⟩,rfl,hx⟩⟩

end BufferedCoreSection
end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.BufferedCoreSection.coreGeometry
#print axioms MHDFourCusp.MHD.GraphVector.BufferedCoreSection.covers_fundamental
