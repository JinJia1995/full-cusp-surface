import MHDFourCusp.TiltedRestart27Sew

/-!
# Agreement and exhaustion on the original maximal development

Each positive-time point of a regular roof has the germ of every
sufficiently wide localized physical prefix. The radius is chosen
uniformly over any bounded part of a cut. Applying exhaustion after
the localization error tends to zero retains the exact energy factor.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Solenoidal
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open FullBoundary
open Divergence (Field SolvesAt)
open scoped ContDiff

variable {R T : ℝ → ℝ} {ε c s : ℝ} {ξ : Space → State}
    {d : Development (perturbedProblem ε ξ)} {N : ℕ} {U : PlaneRays.Profile}

theorem agree (hr : Roof ε T R) (b : Ball c) (hd : Greatest d)
    (div : ∀ z, Divergence.datumDiv ξ z = 0)
    (finite : ∀ D : ℝ, ∃ (η : Space → State) (V : Field),
      Prefix R 1 (datum ε η) V ∧ (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) ∧
      ∀ y : Space, |y 0| ≤ D → η y = ξ y) :
    openRoof R ⊆ d.dom ∧ (∀ z ∈ openRoof R, MaterialPath.physicalDiv d z = 0) ∧
      (∀ z ∈ openRoof R, d.sol z ∈ MHD.oblique) ∧
      (∀ z ∈ openRoof R, 0 < clock z → ContDiffAt ℝ ∞ d.sol z) ∧
      ∀ z ∈ openRoof R, 0 < clock z →
      ∀ D > span z, ∀ (η : Space → State) (V : Field), Prefix R 1 (datum ε η) V →
        (∀ z, Closed R 1 z → V z ∈ Metric.closedBall rest c) →
        (∀ y : Space, |y 0| ≤ D → η y = ξ y) → d.sol =ᶠ[𝓝 z] V := by
  obtain ⟨f,dom,smooth,matchPrefix⟩ := sew hr b finite
  obtain ⟨incl,eq⟩ := hd f
  have mem (z : Point) (hz : z ∈ openRoof R) : z ∈ f.dom := by rwa [dom]
  have germ (z) (hz : z ∈ openRoof R) (ht : 0 < clock z) : d.sol =ᶠ[𝓝 z] f.sol :=
    eventually_of_mem (f.nhds_of_pos (mem z hz) ht) fun _ hy => eq hy
  have regular (z) (hz : z ∈ openRoof R) (ht : 0 < clock z) : ContDiffAt ℝ ∞ d.sol z :=
    (smooth z (mem z hz) ht).congr_of_eventuallyEq (germ z hz ht)
  have h₂ : MaterialPath.InteriorC2 f := fun z hz ht => (smooth z hz ht).of_le (by decide)
  have hb := MaterialPath.constraint_from_perturbation f (Subset.refl _) h₂
    (by rw [unwrap]; exact div)
  refine ⟨fun z h => incl (mem z h),?_,?_,regular,?_⟩
  · intro z hz
    rcases (show 0 ≤ clock z from hz.1).eq_or_lt with he|ht
    · rw [MaterialPath.initial_at d he.symm,MaterialPath.initial_divergence_eq d,unwrap]
      exact div _
    have h := mem z hz
    rw [MaterialPath.physicalDiv_eq d (incl h) ht]
    have hh := hb z h
    rw [MaterialPath.physicalDiv_eq f h ht] at hh
    have df := (germ z hz ht).fderiv_eq (𝕜 := ℝ)
    rw [Divergence.divB_eq ((regular z hz ht).differentiableAt (by simp))]
    rw [Divergence.divB_eq ((smooth z h ht).differentiableAt (by simp))] at hh
    simp only [Divergence.spatial,df]
    exact hh
  · intro z hz
    obtain ⟨η,V,v,vs,trace⟩ := finite (span z)
    rw [eq (mem z hz),matchPrefix z (mem z hz) η V v vs trace]
    exact b.oblique (vs z (openRoof.closed hz))
  · intro z hz ht D hD η V v vs trace
    have near : ∀ᶠ y in 𝓝 z, span y < D :=
      span_cont.continuousAt.eventually_lt continuousAt_const hD
    filter_upwards [f.nhds_of_pos (mem z hz) ht,near] with y hy h
    exact (eq hy).trans (matchPrefix y hy η V v vs (fun x hx => trace x (hx.trans h.le)))

theorem cut_inside (hr : Roof ε T R) (hs : s ∈ Ioo (0:ℝ) 1) (z : Space) :
    push R (event s z) ∈ openRoof R ∧ 0 < clock (push R (event s z)) := by
  change (0 ≤ clock _ ∧ clock _ < R (axis _)) ∧ _
  simp only [clock_push,axis_push,clock_event,axis_event]
  exact ⟨⟨mul_nonneg hs.1.le (hr.positive _),mul_lt_of_lt_one_left (hr.strictly _) hs.2⟩,
    mul_pos hs.1 (hr.strictly _)⟩

theorem cut_density (hr : Roof ε T R) (hs : s ∈ Ioo (0:ℝ) 1) (N : ℕ)
    (regular : ∀ z ∈ openRoof R, 0 < clock z → ContDiffAt ℝ ∞ d.sol z)
    (smooth : under R 1 (fun z => ContDiffAt ℝ ∞ (planeLift U) z)) :
    ContinuousOn (squares R s (raw N (d.sol - planeLift U))) cylinder := by
  unfold squares squareSum
  refine continuousOn_finset_sum _ ?_
  intro i _ z hz
  obtain ⟨hi,ht⟩ := cut_inside hr hs z
  have hh := (regular _ hi ht).sub (smooth s (Ioo_subset_Icc_self hs) z hz)
  exact (((spaceJet_smooth i.2 hh).continuousAt.norm.pow 2).comp (f := fun y => push R (event s y))
    (push_continuous hr.toRegion s).continuousAt).continuousWithinAt

theorem cut_exhaustion {A : ℝ} (hr : Roof ε T R) (hs : s ∈ Ioo (0:ℝ) 1)
    (continuous : ContinuousOn (squares R s (raw N (d.sol - planeLift U))) cylinder)
    (approx : ∀ D : ℝ, ∀ δ > (0:ℝ), ∃ V : Field,
      (∀ z ∈ openRoof R, 0 < clock z → span z < D → d.sol =ᶠ[𝓝 z] V) ∧
      IntegrableOn (squares R s (raw N (V-planeLift U))) cylinder ∧
      energy R s (raw N (V-planeLift U)) ≤ A*(datumEnergy N ξ + δ)) :
    IntegrableOn (squares R s (raw N (d.sol - planeLift U))) cylinder ∧
      energy R s (raw N (d.sol - planeLift U)) ≤ A*datumEnergy N ξ := by
  obtain ⟨_,u,_,_,ceiling⟩ := hr.bounds
  have nonneg (W : Field) (z : Space) : 0 ≤ squares R s (raw N W) z :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply exhaust_bound continuous (fun z _ => nonneg _ z)
  intro L _
  have limit : Tendsto (fun δ : ℝ => A*(datumEnergy N ξ + δ))
      (𝓝[>] 0) (𝓝 (A*datumEnergy N ξ)) := by
    simpa only [add_zero] using
      ((show Continuous (fun δ : ℝ => A*(datumEnergy N ξ + δ)) by fun_prop).continuousWithinAt
        (x := 0) (s := Ioi 0)).tendsto
  apply ge_of_tendsto limit
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  let D := L+2*u+2
  obtain ⟨V,germ,integrable,bound⟩ := approx D δ hδ
  have same : EqOn (squares R s (raw N (d.sol - planeLift U)))
      (squares R s (raw N (V-planeLift U))) (cell L) := by
    intro z hz
    obtain ⟨hi,ht⟩ := cut_inside hr hs z
    have room : span (push R (event s z)) < D := by
      have tx : clock (push R (event s z)) < R (axis (push R (event s z))) := hi.2
      have limit := tx.trans_le (ceiling _).2
      have spatial : |axis (push R (event s z))| ≤ L := by
        rw [axis_push,axis_event]
        exact (mem_cell.mp hz).1
      unfold span D
      linarith only [limit,spatial]
    have equal := (germ _ hi ht room).sub (Filter.EventuallyEq.refl _ (planeLift U))
    unfold squares squareSum
    refine Finset.sum_congr rfl ?_
    intro i _
    exact congrArg (fun v : State => ‖v‖^2)
      (PressureWord.jet_congr equal ((List.ofFn i.2).map some)).eq_of_nhds
  rw [setIntegral_congr_fun (show MeasurableSet (cell L) from measurableSet_Icc) same]
  exact (setIntegral_mono_set integrable (ae_of_all _ fun z => nonneg _ z)
    (cell_subset L).eventuallyLE).trans bound

end MHDFourCusp.MHD.CartesianEnergy.Solenoidal
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.agree
#print axioms MHDFourCusp.MHD.CartesianEnergy.Solenoidal.cut_exhaustion
