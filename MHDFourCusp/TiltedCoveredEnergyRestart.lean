import MHDFourCusp.TiltedCoreSamplesFromEnergy
import MHDFourCusp.TiltedCoveredOldRestart

/-! On a positive-spacing old cut, its actual energy pays for the
needed raw core derivatives. Only the ordinary collars and geometric
coverage are separate inputs. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary Set Filter
open scoped ContDiff Topology

theorem covered_actual_energy_cut_budget {I K : Type} {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    (c a b d ρ H D₀ m M : ℝ) (ha : 0 < a) (hab : a < b)
    (hρ : 0 ≤ ρ) (hBall : StrictTraceBall ρ) (hH : 0 ≤ H) (hD : 0 ≤ D₀) (hm : 0 < m)
    (R T : I → Space → ℝ) (geom : CoveredCutGeometry u c a b d ρ R T)
    (heightWords : ∀ i x (α : List (Fin 3)), 0 < α.length → α.length ≤ 7 →
      ‖Chain.mixed (fun j => (Pi.single j 1 : Space)) α (R i) x‖ ≤ H)
    (B : PressureEnergy.Box) (G : OldCoreGeometry I K B R (fun _ => u.sol) m M)
    (n : ℕ) (μ ε : K → ℝ) (E : ℝ) (hEnergy : OldCoreEnergy G n μ ε E)
    (exterior : I → Space → Prop)
    (outerReg : ∀ i x, exterior i x →
      ContDiffAt ℝ ∞ u.sol (graphEvent (R i) x) ∧
      ∀ β : PressureWord.Word, β.length ≤ 6 →
        ‖PressureWord.jet β u.sol (graphEvent (R i) x)‖ ≤ D₀)
    (cover : ∀ i x, |x 0-c| ≤ b →
      exterior i x ∨ ∃ p : K, G.i p = i ∧ G.phys p = x) :
    ∃ E₁ ≥ (0:ℝ), ∃ g : I → Datum,
      (∀ i, AttachDatum datum u (Metric.closedBall rest ρ) E₁ d (R i) (T i) (g i)) ∧
      ∀ i x, |x 0-c| ≤ a → g i x = u.sol (graphEvent (R i) x) := by
  obtain ⟨core,hi,hp⟩ := old_core_has_samples G hEnergy
  apply covered_cut_budget u c a b d ρ H D₀ m M ha hab hρ hBall hH hD hm R T
    geom heightWords core exterior outerReg
  intro i x hx
  rw [hi,hp]
  exact cover i x hx

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.covered_actual_energy_cut_budget
