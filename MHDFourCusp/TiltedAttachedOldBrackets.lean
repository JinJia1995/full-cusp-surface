import MHDFourCusp.TiltedNativeAttachFamily
import MHDFourCusp.TiltedOldBracketTrace

/-! The initial bracket in the restarted chart is read from the old
physical fluid, including both endpoint derivatives. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp Cusp.FullBoundary Set Filter
open scoped ContDiff Topology

theorem attach_datum_old_pressure {datum : Cauchy.Datum}
    (u : Development (Cauchy.problem Ω datum))
    {ρ E d : ℝ} {R T : Space → ℝ} {g : Datum}
    (h : AttachDatum datum u (Metric.closedBall rest ρ) E d R T g)
    (ell : State →L[ℝ] ℝ) (line : ℝ → Space) (τ l r : ℝ)
    (hd : 0 < d) (hlr : l < r) (hline : Differentiable ℝ line)
    (hBand : ∀ x ∈ Icc l r, R (line x) = τ ∧ T (line x)-R (line x) = d) :
    let F := fun x => ell (g (line x))
    let P := fun x => ell (u.sol (event τ (line x)))
    EqOn F P (Icc l r) ∧ EqOn (deriv F) (deriv P) (Icc l r) := by
  dsimp only
  have hold (x : ℝ) (hx : x ∈ Icc l r) :
      event τ (line x) ∈ u.dom ∧ u.sol (event τ (line x)) = g (line x) := by
    obtain ⟨hr,ht⟩ := hBand x hx
    have hgap : 0 < T (line x)-R (line x) := by rw [ht]; exact hd
    rw [← hr]
    exact h.trace (line x) (sub_pos.mp hgap)
  have heq : EqOn (fun x => ell (g (line x)))
      (fun x => ell (u.sol (event τ (line x)))) (Icc l r) := fun x hx =>
    congrArg ell (hold x hx).2.symm
  refine ⟨heq,fun x hx => ?_⟩
  have hxpos : 0 < clock (event τ (line x)) := by
    rw [clock_event,←(hBand x hx).1]
    exact h.positiveCut (line x)
  have hu := ((u.smooth _ (hold x hx).1).contDiffAt (world_nhds hxpos)).differentiableAt (by simp)
  have hpath : DifferentiableAt ℝ (fun y => event τ (line y)) x := by
    unfold event
    exact (differentiableAt_const (τ • Divergence.dt)).add ((Cartesian.spatial 2).differentiableAt.comp x (hline x))
  exact pressure_closed_bracket_deriv hlr hx heq
    (ell.differentiableAt.comp x ((h.dataSmooth.differentiable (by simp) _).comp x (hline x)))
    (ell.differentiableAt.comp x (hu.comp x hpath))

end MHDFourCusp.MHD.GraphVector
#print axioms MHDFourCusp.MHD.GraphVector.attach_datum_old_pressure
