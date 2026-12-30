import MHDFourCusp.TiltedRestart27Cone

/-!
# A physical development from consistent finite intervals

At a spacetime point choose a prefix whose datum agrees throughout
the backward box. The comparison theorem makes this choice independent
on a neighborhood, including one-sided neighborhoods at the initial
face. The stitched development has the original nonlocalized datum.
-/
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 6400
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {ε c : ℝ} {ξ : Space → State}

theorem sew (hr : Roof ε T R) (b : Ball c)
    (finite : ∀ D : ℝ, ∃ (η : Space → State) (V : Field),
      Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
      ∀ y : Space, |y 0| ≤ D → η y = ξ y) :
    ∃ d : Development (perturbedProblem ε ξ), d.dom = openRoof R ∧
      (∀ z ∈ d.dom, 0 < clock z → ContDiffAt ℝ ∞ d.sol z) ∧
      ∀ z ∈ d.dom, ∀ (η : Space → State) (V : Field), Prefix R 1 (datum ε η) V →
        (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) →
        (∀ y : Space, |y 0| ≤ span z → η y = ξ y) → d.sol z = V z := by
  choose η v pre safe same using finite
  let f : Field := fun z => v (span z) z
  have compare (z : Point) (hz : z ∈ openRoof R) (ζ : Space → State) (W : Field)
      (w : Prefix R 1 (datum ε ζ) W)
      (ws : ∀ z, Closed R 1 z → W z ∈ Metric.closedBall rest c)
      (trace : ∀ y : Space, |y 0| ≤ span z → ζ y = ξ y) : f z = W z :=
    prefix_compare hr b (pre _) w (safe _) ws z hz
      (fun y hy => (same _ y hy).trans (trace y hy).symm)
  have values (z : Point) (hz : z ∈ openRoof R) : f z ∈ Metric.closedBall rest c :=
    safe _ _ (openRoof.closed hz)
  have germ (z : Point) (hz : z ∈ openRoof R) :
      f =ᶠ[𝓝[world 2] z] v (span z+1) := by
    have low : ∀ᶠ q in 𝓝 z, span q < span z+1 :=
      span_cont.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
    have roof : ∀ᶠ q in 𝓝 z, clock q < R (axis q) :=
      clock.continuous.continuousAt.eventually_lt
        (hr.smooth_all.continuous.comp axis.continuous).continuousAt hz.2
    rw [Filter.EventuallyEq,eventually_nhdsWithin_iff]
    filter_upwards [low,roof] with q hq hy
    intro hw
    exact compare q ⟨hw,hy⟩ _ _ (pre _) (safe _) (fun y h => same _ y (h.trans hq.le))
  have inside (z) (hz : z ∈ openRoof R) (ht : 0 < clock z) :
      f =ᶠ[𝓝 z] v (span z+1) := by
    have h := germ z hz
    rwa [nhdsWithin_eq_nhds.mpr (world_nhds ht)] at h
  have trace (z : Point) (hz : clock z = 0) : f z = (perturbedProblem ε ξ).g z := by
    have initial := (pre (span z)).initial (Cartesian.spaceProj 2 z)
    rw [← hz,GraphStep.event_of_point,datum] at initial
    have hD : |Cartesian.spaceProj 2 z 0| ≤ span z := by
      change |axis z| ≤ _
      unfold span
      linarith only [hz]
    rw [same _ _ hD] at initial
    rw [problem_datum]
    exact initial
  have shift (i : Fin 2) (z : Point) : f (Cauchy.shift i z) = f z := by
    have unchanged : span (Cauchy.shift i z) = span z :=
      congrArg (fun p : PlaneFlow.Point => |p.2|+2*p.1+1) (planeProj_shift i z)
    rw [show f (Cauchy.shift i z) = v (span (Cauchy.shift i z)) (Cauchy.shift i z) from rfl,
      unchanged]
    exact (pre (span z)).periodic i z
  have regular (z : Point) (hz : z ∈ openRoof R) : ContDiffWithinAt ℝ 1 f (world 2) z :=
    ((pre (span z+1)).smooth.contDiffAt.of_le (by simp)).contDiffWithinAt.congr_of_eventuallyEq_of_mem
      (germ z hz) hz.1
  have solve (z : Point) (hz : z ∈ openRoof R) (ht : 0 < clock z) :
      Cartesian.equation longitudinal transverse f z := by
    have eq := inside z hz ht
    let V := v (span z+1)
    have hu := (b.safe _ (safe (span z+1) z (openRoof.closed hz))).1
    have hv : Cartesian.equation longitudinal transverse V z :=
      (equations_iff hu (fderiv ℝ V z Divergence.dt) (Divergence.spatial V z)).mpr
        (Divergence.physical_at ((pre _).solves z (openRoof.closed hz)).self_of_nhds)
    simpa only [Cartesian.equation,eq.eq_of_nhds,eq.fderiv_eq,V] using hv
  let d : Development (perturbedProblem ε ξ) := {
    dom := openRoof R
    sol := f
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
    shift := fun i z _ => shift i z
    safe := fun z hz => (b.safe _ (values z hz)).1
    trace := trace
    smooth := regular
    solves := solve
    complete := complete_below_graph (Cauchy.top (fun x _ => R x)) (by norm_num : (0:ℝ) < 7/4)
      (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) hr.admissible.slope
      (fun _ h₀ ht => b.speed ε ξ _ (values _ ⟨h₀,ht⟩)) }
  exact ⟨d,rfl,fun z hz ht =>
    (pre (span z+1)).smooth.contDiffAt.congr_of_eventuallyEq (inside z hz ht),compare⟩

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.sew
