import MHDFourCusp.GeneralVectorTranslate
import MHDFourCusp.TiltedFundamentalRestart
import MHDFourCusp.TiltedCollarIncoming

/-!
# A sharp range bound on the transverse lift of the physical cut
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}

open PressureWord.Top.Joint.Fiber.CollarInverse (fundamental_shift)
open General.Slab (enlarge)
variable {R : Space → ℝ}

theorem lift_value (u : Development (Cauchy.problem W datum)) (h : HeightPeriods R)
    (x : Space) : ∃ y : Space, y 0 = x 0 ∧ (∀ j : Fin 2, y j.succ ∈ Icc 0 (2*Real.pi)) ∧
      (graphEvent R y ∈ u.dom →
        graphEvent R x ∈ u.dom ∧ u.sol (graphEvent R x) = u.sol (graphEvent R y)) := by
  obtain ⟨v,hv,cell,shift⟩ := fundamental_shift x
  refine ⟨x+v,by simp only [Pi.add_apply,hv,add_zero],cell,?_⟩
  have eq : R (x+v) = R x := by
    have per := shift (R ∘ Cartesian.spaceProj 2) (by
      intro j p
      simp only [Function.comp_apply,map_add,map_smul,PressureRows.dy,Divergence.dx,
        ← Cartesian.spatial_single,Cartesian.spaceProj_spatial]
      exact h j _)
    simpa only [Function.comp_apply,map_add,Cartesian.spaceProj_spatial] using
      per (Cartesian.spatial 2 x)
  have graph : graphEvent R (x+v) = graphEvent R x + Cartesian.spatial 2 v := by
    simp only [graphEvent,event,eq,map_add,add_assoc]
  let value : Point → Option State := fun p => by
    classical
    exact if p ∈ u.dom then some (u.sol p) else none
  have per := shift value (by
    intro j p
    classical
    have iff : p+(2*Real.pi) • PressureRows.dy j ∈ u.dom ↔ p ∈ u.dom := u.periodic j p
    by_cases a : p ∈ u.dom
    · simp only [value,if_pos (iff.mpr a),if_pos a]
      exact congrArg some (u.shift j p a)
    · simp only [value,if_neg (mt iff.mp a),if_neg a])
  have same : value (graphEvent R (x+v)) = value (graphEvent R x) := by
    rw [graph,per]
  intro hy
  classical
  by_cases hx : graphEvent R x ∈ u.dom
  · simp only [value,if_pos hx,if_pos hy,Option.some.injEq] at same
    exact ⟨hx,same.symm⟩
  simp only [value,if_neg hx,if_pos hy,reduceCtorEq] at same

theorem lift_bounds (room : Room U W ρ) (u : Development (Cauchy.problem W datum))
    (hR : Continuous R) (hPer : HeightPeriods R) (hp : ∀ x, 0 < R x)
    {C : ℝ} (x : Space)
    (hCell : ∀ y : FullAtlas.Y 2, (∀ j, y j ∈ Icc 0 (2*Real.pi)) →
      let z := normalPoint (x 0) y
      graphEvent R z ∈ u.dom ∧ u.sol (graphEvent R z) ∈ Metric.closedBall U ρ ∧
      CutTraceBound u.sol R C z) :
    graphEvent R x ∈ u.dom ∧ u.sol (graphEvent R x) ∈ Metric.closedBall U ρ ∧
      CutTraceBound u.sol R C x := by
  have eq (y : Space) : normalPoint (y 0) (fun j => y j.succ) = y := by
    funext j
    cases j using Fin.cases <;> rfl
  obtain ⟨y,hy,ang,same⟩ := lift_value u hPer x
  have data := hCell (fun j => y j.succ) ang
  dsimp only at data
  rw [← hy,eq] at data
  have hit := same data.1
  refine ⟨hit.1,hit.2.symm ▸ data.2.1,?_⟩
  have le : Metric.closedBall U ρ ⊆ Metric.closedBall rest (ρ+dist U rest) := by
    intro v hv
    exact Metric.mem_closedBall.mpr ((dist_triangle _ U _).trans
      (add_le_add (Metric.mem_closedBall.mp hv) le_rfl))
  have lift := tilted_cut_trace_periodic (enlarge room.ambient u) hR hPer hp
    (ρ+dist U rest) C (x 0) (fun v hv =>
      ⟨(hCell v hv).1,le (hCell v hv).2.1,(hCell v hv).2.2⟩) (fun j => x j.succ)
  dsimp only at lift
  rw [eq] at lift
  exact lift.2.2

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.lift_value
#print axioms MHDFourCusp.MHD.GraphVector.Centered.lift_bounds
