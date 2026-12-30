import MHDFourCusp.ReachRoof
import MHDFourCusp.MaterialPath

/-!
# A regular perturbed solution in the full MHD development

The small ball is used only to check the speed on the constructed
piece. The competing developments are allowed to take values in the
whole positive-pressure set.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {θ ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {C τ a x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}

open Cusp.FullBoundary

def asDatum (ξ : Space → State) : Cauchy.Datum :=
  fun x y => ξ (Cartesian.joinSpace 2 (x,y))

theorem unwrap (ξ : Space → State) : MaterialPath.datum (asDatum ξ) = ξ := by
  funext z
  change ξ (Cartesian.joinSpace 2 (z 0,fun i => z i.succ)) = ξ z
  apply congrArg ξ
  funext i
  cases i using Fin.cases <;> simp only [Cartesian.joinSpace_zero,Cartesian.joinSpace_succ]

def perturbedProblem (ε : ℝ) (ξ : Space → State) :=
  Cauchy.problem Ω (Cauchy.initial ε (asDatum ξ))

theorem problem_datum (ε : ℝ) (ξ : Space → State) (z : Point) :
    (perturbedProblem ε ξ).g z = datum ε ξ (Cartesian.spaceProj 2 z) := by
  have hh := congrFun (unwrap ξ) (Cartesian.spaceProj 2 z)
  exact congrArg (data ε (axis z) + ·) hh

def openRoof (R : ℝ → ℝ) := Cauchy.under (fun x _ => R x)

theorem openRoof.closed {z} (hz : z ∈ openRoof R) : Closed R 1 z :=
  ⟨hz.1,by rw [one_mul]; exact le_of_lt hz.2⟩

theorem Roof.admissible (hr : Roof ε T R) : Cauchy.Admissible (fun x _ => R x) := by
  refine ⟨fun x _ => hr.strictly x,?_,?_⟩
  · intro i z
    exact congrArg (fun p : PlaneFlow.Point => R p.2) (planeProj_shift i z)
  intro z w
  have hx : |axis z - axis w| ≤ dist z w := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z w (some 0)
  have h := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hr.smooth_all.differentiable (by simp) x)
    (C := 1/2) (fun x _ => by rw [Real.norm_eq_abs]; exact hr.slope x)
    (mem_univ (axis w)) (mem_univ (axis z))
  rw [Real.norm_eq_abs,Real.norm_eq_abs] at h
  exact ((le_abs_self _).trans h).trans (by linarith only [hx,dist_nonneg (x := z) (y := w)])

structure Ball (c : ℝ) : Prop where
  pos : 0 < c
  safe : GraphStep.Safe (Metric.closedBall rest c)
  oblique : Metric.closedBall rest c ⊆ MHD.oblique
  speed : ∀ (ε : ℝ) (ξ : Space → State) (u : State), u ∈ Metric.closedBall rest c →
    ∀ w ∈ (perturbedProblem ε ξ).B u, ‖w‖ ≤ 7/4

theorem exists_ball : ∃ c, Ball c := by
  obtain ⟨r,hr,ho,hs⟩ := ConeSpeed.closed_ball_speed ConeSpeed.speed_margin
  refine ⟨r,hr,fun u hu => ⟨(ho hu).1,(hs u hu 0).le⟩,ho,?_⟩
  intro ε ξ u hu w hw
  have h := ConeSpeed.common_bound ho hs (Cauchy.initial ε (asDatum ξ))
  have hsys := symmetric_on domain_open (Subset.refl Ω)
  exact FullBoundary.contains_propagation (Q := perturbedProblem ε ξ) hsys
    (fun _ hu => (ho hu).1) (by norm_num : (1:ℝ) ≤ 7/4) h u hu hw

variable (hr : Roof ε T R) (hc : Ball c) (v : Prefix R 1 (datum ε ξ) V)
  (hs : ∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c)

def piece (hr : Roof ε T R) (hc : Ball c) (v : Prefix R 1 (datum ε ξ) V)
    (hs : ∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) :
    Development (perturbedProblem ε ξ) where
  dom := openRoof R
  sol := V
  nonneg := fun _ h => h.1
  relative := hr.admissible.relative
  initial := fun z hz => ⟨hz.ge,hz.trans_lt (hr.strictly _)⟩
  segment := by
    intro z hz s he
    simp only [openRoof,Cauchy.under,mem_setOf_eq,Cauchy.top,vertical,
      FullAtlas.time_event,FullAtlas.long_event]
    exact ⟨he.1,he.2.trans_lt hz.2⟩
  periodic := by
    intro i z
    change Cauchy.shift i z ∈ Cauchy.under (fun x _ => R x) ↔ _
    simp only [openRoof,plane_under,planeProj_shift]
  shift := fun i z _ => v.periodic i z
  safe := fun z hz => (hc.safe _ (hs z (openRoof.closed hz))).1
  trace := by
    intro z hz
    rw [problem_datum,← v.initial,← show clock z = 0 from hz,GraphStep.event_of_point]
  smooth := fun _ _ => (v.smooth.contDiffAt.of_le (by simp)).contDiffWithinAt
  solves := fun z hz _ => (equations_iff (hc.safe _ (hs z (openRoof.closed hz))).1
    (fderiv ℝ V z Divergence.dt) (Divergence.spatial V z)).mpr
      (Divergence.physical_at (v.solves z (openRoof.closed hz)).self_of_nhds)
  complete := complete_below_graph (Cauchy.top (fun x _ => R x)) (by norm_num : (0:ℝ) < 7/4)
    (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) hr.admissible.slope
    (fun _ h₀ ht => hc.speed ε ξ _ (hs _ (openRoof.closed ⟨h₀,ht⟩)))

end MHDFourCusp.MHD.CartesianEnergy
end
