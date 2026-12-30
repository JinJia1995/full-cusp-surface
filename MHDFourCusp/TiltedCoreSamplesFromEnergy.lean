import MHDFourCusp.TiltedRealCutBudget
import MHDFourCusp.TiltedPrimalCoreBounds

/-! Fill the central trace samples from the energy of the actual old
tilted cut, keeping separate bounds for the zero-order raw fields. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2200000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Set Filter MeasureTheory
open PressureEnergy (Box)
open PressureWord (Point)
open PressureRows (Chart D db)
open PressureWord.Ordinary (Bound)
open PressureWord.Ordinary.CoreTrace (clockMap map)
open PressureWord.Recovery.Product (pulledScaledDensity)
open scoped ContDiff Topology

structure OldCoreGeometry (I K : Type) (b : Box)
    (R : I → Space → ℝ) (old : I → Divergence.Field) (m M : ℝ) where
  i : K → I
  q : K → Chart
  a : K → ℝ
  s : K → ℝ
  lapse : K → Point → ℝ
  y : K → PressureWord.Top.Cell b
  phys : K → Space
  lapseSmooth : ∀ p, ContDiff ℝ ∞ (lapse p)
  lapseNormal : ∀ p w (t : ℝ), lapse p (w+t • db) = lapse p w
  lapseFlat : ∀ p, D db (lapse p) (PressureEnergy.event (s p) (y p)) = 0
  smoothChart : ∀ p, PressureWord.Smooth (q p)
    (clockMap (a p) (lapse p) (PressureEnergy.event (s p) (y p)))
  spacing : ∀ p, (q p).J
    (clockMap (a p) (lapse p) (PressureEnergy.event (s p) (y p))) ∈ Icc m M
  mapsTo : ∀ p, map ((q p).Φ ∘ clockMap (a p) (lapse p))
    (PressureEnergy.event (s p) (y p)) = event (s p) (phys p)
  oldField : ∀ p, (q p).u =ᶠ[𝓝 ((q p).graph
    (clockMap (a p) (lapse p) (PressureEnergy.event (s p) (y p))))] old (i p)
  height : ∀ p, R (i p) =ᶠ[𝓝 (phys p)] fun v => a p+s p*lapse p (event (s p) v)

structure OldCoreEnergy {I K : Type} {b : Box} {R : I → Space → ℝ}
    {old : I → Divergence.Field} {m M : ℝ} (G : OldCoreGeometry I K b R old m M)
    (n : ℕ) (μ ε : K → ℝ) (E : ℝ) where
  width : b.lo 0 < b.hi 0
  order : 16 ≤ n
  nonneg : 0 ≤ E
  posWeight : ∀ p, 0 < μ p
  spacingNonneg : ∀ p (v : PressureWord.Top.Cell b), 0 ≤ (G.q p).J
    (clockMap (G.a p) (G.lapse p) (PressureEnergy.event (G.s p) v))
  near : K → Set Point
  openNear : ∀ p, IsOpen (near p)
  cutNear : ∀ p (v : PressureWord.Top.Cell b), PressureEnergy.event (G.s p) v ∈ near p
  stateSmooth : ∀ p, ContDiffOn ℝ ∞
    (PressureWord.state (G.q p) ∘ clockMap (G.a p) (G.lapse p)) (near p)
  positionSmooth : ∀ p, ContDiffOn ℝ ∞
    ((G.q p).Φ ∘ clockMap (G.a p) (G.lapse p)) (near p)
  integrable : ∀ p, Integrable (fun v : PressureWord.Top.Cell b =>
    pulledScaledDensity (G.q p) (clockMap (G.a p) (G.lapse p)) (ε p) n (μ p)
      (PressureEnergy.event (G.s p) v)) (Cusp.Cell.cellVolume b.lo b.hi)
  density : ∀ p, (∫ v : PressureWord.Top.Cell b,
    pulledScaledDensity (G.q p) (clockMap (G.a p) (G.lapse p)) (ε p) n (μ p)
      (PressureEnergy.event (G.s p) v) ∂Cusp.Cell.cellVolume b.lo b.hi) ≤ E
  stateValue : PressureWord.Ordinary.Bound (fun p => (G.q p).U (clockMap (G.a p) (G.lapse p)
    (PressureEnergy.event (G.s p) (G.y p))))
  positionValue : PressureWord.Ordinary.Bound (fun p => (G.q p).Φ (clockMap (G.a p) (G.lapse p)
    (PressureEnergy.event (G.s p) (G.y p))))

theorem old_core_has_samples {I K : Type} {b : Box} {R : I → Space → ℝ}
    {old : I → Divergence.Field} {m M : ℝ} (G : OldCoreGeometry I K b R old m M)
    {n : ℕ} {μ ε : K → ℝ} {E : ℝ} (H : OldCoreEnergy G n μ ε E) :
    ∃ S : RealCoreSamples I K R old m M, S.i = G.i ∧ S.phys = G.phys := by
  obtain ⟨hU,hX⟩ := PressureWord.Top.cut_primal_smooth_bounds b H.width G.q
    (fun p => clockMap (G.a p) (G.lapse p)) H.near G.s μ ε G.y n 6 E
    (by decide) H.order H.posWeight H.nonneg H.spacingNonneg H.openNear H.cutNear
    H.stateSmooth H.positionSmooth H.integrable H.density H.stateValue H.positionValue
  exact ⟨⟨G.i,G.q,G.a,G.s,G.lapse,fun p => PressureEnergy.event (G.s p) (G.y p),G.phys,
    G.lapseSmooth,G.lapseNormal,G.lapseFlat,G.smoothChart,G.spacing,hX,hU,G.mapsTo,G.oldField,G.height⟩,
    rfl,rfl⟩

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.old_core_has_samples

