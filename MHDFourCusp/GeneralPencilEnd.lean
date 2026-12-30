import MHDFourCusp.TiltedMovingAngular

/-!
# Sharp state drift up to the final pressure label
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Chart Axis dy)
open CartesianEnergy (perturbedProblem)
open Roof (Base below slab terminal follow)
open Lifted (readTilt)

open scoped ContDiff

theorem Budget.end_range (w : Budget) (i : Family) (M : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {U₀ : State} {ξ : PressureEnergy.Space → State}
      {u : Development (perturbedProblem ε ξ)} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ κ c k A : ℝ} {T : Angles → ℝ} {Y : Angles → Point}
      (h : CenteredPencil u q₀ t₀ i ε κ w a b T Y),
      0 < t₀ → Source u q₀ t₀ ε c k A a b →
      (∀ y : Icc a b, dist (q₀.args (atLabel t₀ y)) (U₀,0) ≤ M*ε) →
      ∀ z, let F := follow T h.label h.field z
           F.2.1.1 = 0 ∧ dist (pressureArgs F) (U₀,0) ≤ ε^5+M*ε := by
  filter_upwards [w.final_range i] with ε range U₀
  intro ξ u q₀ a b t₀ κ c k A T Y h started src entry z F
  let d := h.trial z
  let y := h.center z
  obtain ⟨X,Z,R,D,tr⟩ := (h.sheet z).dynamics.cusp
  rw [h.chart,h.map,h.time] at tr
  obtain ⟨_,eq,_⟩ := h.terminal_matches started z (h.phase z) tr
  have read : F = Z y := eq
  refine ⟨?_,?_⟩
  · rw [read,tr.spacing]
    exact h.zero z
  · have drift := (range d y (Z y) (tr.packed.tendsto_at y)).1
    apply (dist_triangle _ (q₀.args (atLabel t₀ y)) _).trans
    refine add_le_add ?_ (entry y)
    rw [read,← d.source_args y (src.smooth y) (src.field y)]
    exact (pressureArgs_dist _ (state d.q (d.F (atLabel 0 y)))).trans
      (by rwa [dist_eq_norm])

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.end_range
