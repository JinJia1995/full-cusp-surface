import MHDFourCusp.DifferenceTrace

/-!
# The reference on every smooth subgraph with a time margin

The two transverse derivatives of the reference vanish. The
perturbation itself has no plane symmetry assumption. In this
file the amplitude and the reference are already fixed.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L : ℝ} {n N : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {z : Point} {V : Field}

structure Interior (ε : ℝ) (T R : ℝ → ℝ) : Prop extends Region R where
  margin : ∀ y, R y < lowered T (ε^50/2) y

theorem down (he : 0 < ε) (g : OnGraph ε B m n T U τ x)
    (hh : ε^50/2 < D) (hh' : D ≤ ε^50) : Interior ε T (lowered T D) := by
  have h := g.graphs _ ⟨hh.le,hh'⟩
  exact ⟨⟨h.smooth.of_le (by decide),fun y => (div_pos
    (div_pos Family.rightFast.τ_pos (by norm_num)) he).le.trans (h.lower y),
    Regional.deriv_bound h.slope⟩,fun y => sub_lt_sub_left hh (T y)⟩

theorem projected (R : ℝ → ℝ) (s : ℝ) (y : Space) :
    planeProj (push R (event s y)) = (s * R (y 0),y 0) := by
  change (clock _,axis _) = _
  rw [clock_push,axis_push,axis_event,clock_event]

theorem Interior.below (h : Interior ε T R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => PlaneFlow.Below (lowered T (ε^50/2)) (planeProj z)) := by
  intro s hs y _
  rw [projected]
  exact ⟨mul_nonneg hs.1 (h.positive _),
    (mul_le_of_le_one_left (h.positive _) (hs.2.trans ht.2)).trans_lt (h.margin _)⟩

theorem interior_point (he : 0 < ε) {p : PlaneFlow.Point}
    (hp : PlaneFlow.Below (lowered T (ε^50/2)) p) : PlaneFlow.Below T p :=
  ⟨hp.1,hp.2.trans (sub_lt_self _ (half_pos (pow_pos he 50)))⟩

theorem extracted (h : Regular T U ε) (hz : PlaneFlow.Below T (planeProj z)) :
    ContDiffAt ℝ ∞ (planeLift U) z ∧ SolvesAt (planeLift U) z ∧
      SpatialBound (planeLift U) z (size U (planeProj z)) := by
  have hU := h.physical (planeProj z) hz
  have hf : fderiv ℝ (planeLift U) z = (fderiv ℝ U (planeProj z)).comp planeProj := by
    rw [planeLift,fderiv_comp z hU.diff planeProj.differentiableAt,planeProj.fderiv]
  refine ⟨(h.smooth _ hz).self_of_nhds.comp z planeProj.contDiff.contDiffAt,
    ⟨hU.admissible.1,?_⟩,?_⟩
  · simp only [residual,Divergence.dt,Divergence.spatial,Divergence.dx,hf,
      ContinuousLinearMap.comp_apply,planeProj_time,planeProj_long,planeProj_trans]
    rw [Fin.sum_univ_succ]
    simp [hU.ambient.self_of_nhds,planeLift,longitudinal]
  · intro j
    cases j using Fin.cases with
    | zero =>
      rw [Divergence.spatial,Divergence.dx,hf,ContinuousLinearMap.comp_apply,planeProj_long]
      exact le_rfl
    | succ i =>
      rw [Divergence.spatial,Divergence.dx,hf,ContinuousLinearMap.comp_apply,planeProj_trans,
        map_zero,norm_zero]
      exact norm_nonneg _

theorem plane_periodic (U : PlaneRays.Profile) : periodic (planeLift U) := by
  intro i z
  simp only [planeLift,Function.comp_apply,map_add,map_smul,vec,planeProj_trans,smul_zero,add_zero]

theorem ref_solution (he : 0 < ε) (g : Reference N ε B m L n T U τ x)
    (h : Regular T U ε) (hr : Interior ε T R) (ht : θ ∈ Icc (0:ℝ) 1)
    (hl : L*ε ≤ r) :
    Solution (Metric.closedBall rest r) R θ (planeLift U) := by
  have ht' := fun s hs y hy => interior_point he (hr.below ht s hs y hy)
  refine ⟨?_,?_,?_,plane_periodic U⟩
  · intro s hs y hy
    rw [Metric.mem_closedBall,dist_eq_norm]
    exact (g.state _ (ht' s hs y hy)).trans hl
  · exact fun s hs y hy => (extracted h (ht' s hs y hy)).1.of_le (by simp)
  · exact fun s hs y hy => (extracted h (ht' s hs y hy)).2.1

theorem ref_gradient (he : 0 < ε) (g : Reference N ε B m L n T U τ x)
    (h : Regular T U ε) (hr : Interior ε T R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => SpatialBound (planeLift U) z (majorant ε B τ (clock z))) := by
  intro s hs y hy j
  have h₀ := hr.below ht s hs y hy
  exact ((extracted h (interior_point he h₀)).2.2 j).trans (g.pointwise _ le_rfl _ h₀)

end MHDFourCusp.MHD.CartesianEnergy
end
