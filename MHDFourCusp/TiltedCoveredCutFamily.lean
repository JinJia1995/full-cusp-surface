import MHDFourCusp.TiltedRealCutBudget
import MHDFourCusp.TiltedNativeAttachFamily

/-! The finite-energy data are made from the genuine trace on the
covered part of each graph in the same old development. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary Set Filter
open scoped ContDiff Topology

structure CoveredCutGeometry {I : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum)) (c a b d ρ : ℝ)
    (R T : I → Space → ℝ) : Prop where
  cutSmooth : ∀ i, ContDiff ℝ ∞ (R i)
  roofSmooth : ∀ i, ContDiff ℝ ∞ (T i)
  cutPeriodic : ∀ i, HeightPeriods (R i)
  roofPeriodic : ∀ i, HeightPeriods (T i)
  cutSlope : ∀ i x, slopeSize (grad (R i) x) ≤ 9/16
  roofSlope : ∀ i x, slopeSize (grad (T i) x) ≤ 9/16
  cutPositive : ∀ i x, 0 < R i x
  roofGap : ∀ i x, 0 ≤ T i x-R i x ∧ T i x-R i x ≤ d
  flatCut : ∀ i, ∃ a₀ : ℝ, ∀ x, a < |x 0-c| → R i =ᶠ[𝓝 x] fun _ => a₀
  raisedSupport : ∀ i x, R i x < T i x → |x 0-c| ≤ a
  covered : ∀ i x, |x 0-c| ≤ b → graphEvent (R i) x ∈ u.dom
  small : ∀ i x, |x 0-c| ≤ b → u.sol (graphEvent (R i) x) ∈ Metric.closedBall rest ρ

theorem covered_cut_budget {I K : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    (c a b d ρ H D₀ m M : ℝ) (ha : 0 < a) (hab : a < b)
    (hρ : 0 ≤ ρ) (hBall : StrictTraceBall ρ) (hH : 0 ≤ H) (hD : 0 ≤ D₀) (hm : 0 < m)
    (R T : I → Space → ℝ)
    (geom : CoveredCutGeometry u c a b d ρ R T)
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H)
    (core : RealCoreSamples I K R (fun _ => u.sol) m M)
    (exterior : I → Space → Prop)
    (outerReg : ∀ i x, exterior i x →
      ContDiffAt ℝ ∞ u.sol (graphEvent (R i) x) ∧
      ∀ β : PressureWord.Word, β.length ≤ 6 →
        ‖PressureWord.jet β u.sol (graphEvent (R i) x)‖ ≤ D₀)
    (cover : ∀ i x, |x 0-c| ≤ b →
      exterior i x ∨ ∃ p : K, core.i p = i ∧ core.phys p = x) :
    ∃ B ≥ (0:ℝ), ∃ g : I → Datum,
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) B d (R i) (T i) (g i)) ∧
      ∀ i x, |x 0-c| ≤ a → g i x = u.sol (graphEvent (R i) x) := by
  have hp (i : I) (j : Fin 2) (x : Space) (hx : |x 0-c| ≤ b) :
      u.sol (graphEvent (R i) (x+(2*Real.pi) • (Pi.single j.succ 1 : Space))) =
        u.sol (graphEvent (R i) x) := by
    have h := u.shift j (graphEvent (R i) x) (geom.covered i x hx)
    have he : graphEvent (R i) (x+(2*Real.pi) • (Pi.single j.succ 1 : Space)) =
        graphEvent (R i) x + (2*Real.pi) • Cartesian.e (some j.succ) := by
      unfold graphEvent
      rw [geom.cutPeriodic i j x]
      simp only [event,map_add,map_smul,Cartesian.spatial_single,add_assoc]
    rw [he]
    exact h
  obtain ⟨B,hB,g,hg⟩ := finite_budget_from_actual_core_and_collars (fun _ => u.sol) R
    c a b ρ H D₀ m M ha hab hρ hH hD hm geom.cutSmooth
    (fun i x hx => by
      obtain ⟨a₀,h₀⟩ := geom.flatCut i
      funext j
      unfold grad
      rw [(h₀ x hx).fderiv_eq,fderiv_const]
      rfl) geom.cutSlope heightWords core exterior outerReg cover geom.small hp
  refine ⟨B,hB,g,?_,fun i => (hg i).2.2.1⟩
  intro i
  obtain ⟨hgs,hgp,hTrace,hBound⟩ := hg i
  exact covered_attach_datum u hab.le hBall (geom.cutSmooth i) (geom.roofSmooth i)
    (geom.cutPeriodic i) (geom.roofPeriodic i) hgs hgp hBound (geom.cutPositive i)
    (geom.cutSlope i) (geom.roofSlope i) (geom.roofGap i) (geom.flatCut i)
    (geom.raisedSupport i) (geom.covered i) (geom.small i) hTrace

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.covered_cut_budget

