import MHDFourCusp.GeneralGraphRegular
import MHDFourCusp.GeneralSlab
import MHDFourCusp.PlaneDevelopment

/-!
# General plane solutions in a three-dimensional Cauchy development

Lift the actual plane field. The state neighborhood can be arbitrarily
small provided it contains this field. Agreement inside its subgraph
gives agreement of full derivatives on every incoming ray. Restriction
to a fixed transverse point then excludes any extension at its endpoint.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8600
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open FullAtlas (event)
open FullCover (Angles)
open Cartesian (time e)
open PlaneFlow (Below)
open Regional (planeLift planeProj planeProj_event planeLift_event planeProj_shift
  planeProj_time planeProj_long planeProj_trans)
open scoped ContDiff

variable {b ε r : ℝ} {φ : ℝ → State} {T : ℝ → ℝ} {U : PlaneRays.Profile}

theorem Patch.admissible (h : Patch b φ ε T U) :
    Cauchy.Admissible (fun x _ => T x) := by
  refine ⟨fun x _ => h.2.1 x,?_,?_⟩
  · intro i p
    exact congrArg (fun z : PlaneFlow.Point => T z.2) (planeProj_shift i p)
  intro p q
  have hx : |Cartesian.longitudinal 2 p - Cartesian.longitudinal 2 q| ≤ dist p q := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist p q (some 0)
  exact (h.1 _ _).trans (by linarith only [hx,dist_nonneg (x := p) (y := q)])

theorem Patch.lift (h : Patch b φ ε T U) {W : Set State} (hs : ∀ z, Below T z → U z ∈ W) :
    Cauchy.Regular W (cauchyDatum b φ ε 0) (fun x _ => T x) (planeLift U) := by
  refine ⟨fun p hp => hs _ hp,?_,?_,?_,?_⟩
  · intro x y
    rw [planeLift_event,h.2.2.1,cauchyDatum,CartesianEnergy.asDatum,datum,
      Cartesian.joinSpace_zero,Pi.zero_apply,add_zero]
  · intro i p _
    simp [planeLift]
  · intro p hp
    have hc := (h.2.2.2.2 (planeProj p) hp).self_of_nhds
    exact ((hc.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp p
      planeProj.contDiff.contDiffAt).contDiffWithinAt
  · intro p hp _
    have hU := h.2.2.2.1 (planeProj p) hp
    apply (MHD.equations_iff hU.admissible.1 _ _).mp
    have hf : fderiv ℝ (planeLift U) p = (fderiv ℝ U (planeProj p)).comp planeProj := by
      rw [planeLift,fderiv_comp p hU.diff planeProj.differentiableAt,planeProj.fderiv]
    simp only [Divergence.dt,Divergence.spatial,Divergence.dx,hf,
      ContinuousLinearMap.comp_apply,planeProj_time,planeProj_long,planeProj_trans]
    simp [hU.ambient.self_of_nhds,planeLift]

theorem zero_div (h : PlaneProfile φ) (b ε : ℝ) (x : PressureEnergy.Space) :
    Divergence.datumDiv (MaterialPath.datum (cauchyDatum b φ ε 0)) x = 0 := by
  have hz : DifferentiableAt ℝ (0 : PressureEnergy.Space → State) x := differentiableAt_const _
  rw [cauchyDatum,CartesianEnergy.unwrap,divergence h b ε hz]
  simp [Divergence.datumDiv]

def PlaneLifted {W : Set State} (d : Development (Cauchy.problem W (cauchyDatum b φ ε 0)))
    (T : ℝ → ℝ) (U : PlaneRays.Profile) : Prop :=
  Greatest d ∧ d.dom = unionDom (Cauchy.problem W (cauchyDatum b φ ε 0)) ∧ Slab.Physical d ∧
  Cauchy.under (fun x _ => T x) ⊆ d.dom ∧ EqOn d.sol (planeLift U) (Cauchy.under (fun x _ => T x)) ∧
  (∀ p, Below T (planeProj p) → 0 < time 2 p → ContDiffAt ℝ ∞ d.sol p ∧
    fderiv ℝ d.sol p = (fderiv ℝ U (planeProj p)).comp planeProj) ∧
  ∀ {X : PlaneEquations.Scalar} {a t x : ℝ},
    PlaneEndpoint.Singular U X a t x → Regional.Incoming T X a t →
    ∀ y : Angles, event t x y ∈ frontier d.dom ∧ event t x y ∉ d.dom

theorem Patch.maximal (h : Patch b φ ε T U) (hφ : PlaneProfile φ)
    (safe : Slab.Safe r) (hb : b ∈ fields)
    (hs : ∀ z, Below T z → U z ∈ Metric.ball (background b) r)
    {W : Set State} (op : IsOpen W) (press : W ⊆ Ω) (sub : Metric.ball (background b) r ⊆ W) :
    ∃ d : Development (Cauchy.problem W (cauchyDatum b φ ε 0)), PlaneLifted d T U := by
  let f := Slab.enlarge sub ((h.lift hs).development (safe.cone hb).1 h.admissible)
  obtain ⟨d,hd,dom,_⟩ := Cauchy.maximal op press f
  obtain ⟨live,agree⟩ := hd f
  refine ⟨d,hd,dom,MaterialPath.physical_C1 d press (zero_div hφ b ε),live,agree,?_,?_⟩
  · intro p hp ht
    have near : d.sol =ᶠ[𝓝 p] planeLift U :=
      eventually_of_mem (f.nhds_of_pos hp ht) (fun _ h' => agree h')
    have reg := (h.2.2.2.2 (planeProj p) hp).self_of_nhds
    refine ⟨(reg.comp p planeProj.contDiff.contDiffAt).congr_of_eventuallyEq near,?_⟩
    rw [near.fderiv_eq,planeLift,fderiv_comp p (reg.differentiableAt (by simp))
      planeProj.differentiableAt,planeProj.fderiv]
  intro X a t x sing hi y
  exact Regional.frontier_of_lift sing hi f rfl rfl d hd y

theorem PlaneLifted.rate {W : Set State}
    {d : Development (Cauchy.problem W (cauchyDatum b φ ε 0))} (h : PlaneLifted d T U)
    {X : PlaneEquations.Scalar} {a t : ℝ} (hi : Regional.Incoming T X a t) {c : State}
    (hc : Tendsto (fun s => (t-s) • fderiv ℝ U (Interaction.graph X (s,a)) (0,1))
      (𝓝[<] t) (𝓝 c)) (y : Angles) :
    Tendsto (fun s => (t-s) • fderiv ℝ d.sol (event s (X (s,a)) y) (e (some 0)))
      (𝓝[<] t) (𝓝 c) := by
  refine hc.congr' ?_
  filter_upwards [hi,Ioo_mem_nhdsLT hi.positive] with s hs ht
  have hp : Below T (planeProj (event s (X (s,a)) y)) := by rw [planeProj_event]; exact hs
  rw [(h.2.2.2.2.2.1 _ hp (by simpa using ht.1)).2,ContinuousLinearMap.comp_apply,
    planeProj_long,planeProj_event]
  rfl

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Patch.maximal
#print axioms MHDFourCusp.MHD.General.PlaneLifted.rate
