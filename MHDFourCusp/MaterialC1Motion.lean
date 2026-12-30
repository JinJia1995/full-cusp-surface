import MHDFourCusp.MaterialC1Bound
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Differentiation on a compact material tube

An interior tube has positive distance from the boundary. The derivative
under the integral is dominated using only the first jet on this tube.
The domination constant used here may depend on the radius. The bound
on the resulting derivative in MaterialC1Bound is uniform in the radius.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8100
noncomputable section
namespace MHDFourCusp.MHD.Divergence.Average
open MeasureTheory Filter Set Topology
open scoped ContDiff

variable {γ A : ℝ → Point} {a b r t : ℝ} {f g : Scalar} {U : Field}

private theorem apply_cont {X : Type} [TopologicalSpace X]
    {L : X → Point →L[ℝ] ℝ} {w : X → Point} {x : X}
    (h : ContinuousAt L x) (hw : ContinuousAt w x) :
    ContinuousAt (fun z => L z (w z)) x := by
  have he : Continuous (fun z : (Point →L[ℝ] ℝ) × Point => z.1 z.2) :=
    continuous_fst.clm_apply continuous_snd
  exact he.continuousAt.comp (h.prodMk_nhds hw)

theorem motion_pair (ode : ∀ s ∈ Icc a b, HasDerivAt γ (A s) s)
    (ha : ∀ s ∈ Icc a b, ContinuousAt A s) (hf : Continuous f)
    (reg : ∀ s ∈ Icc a b, ∀ y ∈ K, ContDiffAt ℝ 1 g (sample (γ s) r y))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => pair (γ s) r f g) (pair (γ t) r f (D (A t) g)) t := by
  let F := fun s y => f y * g (sample (γ s) r y)
  let G := fun s y => f y * D (A s) g (sample (γ s) r y)
  have joint : ContinuousOn (Function.uncurry G) (Icc a b ×ˢ K) := by
    rintro ⟨s,y⟩ ⟨hs,hy⟩
    have cont : ContinuousAt (fun z : ℝ × Point => sample (γ z.1) r z.2) (s,y) :=
      ((ode s hs).continuousAt.comp continuous_fst.continuousAt).add
        (continuous_const.smul continuous_snd).continuousAt
    have hd := ((reg s hs y hy).fderiv_right (m := 0) (by simp)).continuousAt
    exact (((hf.comp continuous_snd).continuousAt).mul
      (apply_cont (hd.comp (f := fun z : ℝ × Point => sample (γ z.1) r z.2) (x := (s,y)) cont)
        ((ha s hs).comp (f := Prod.fst) (x := (s,y)) continuous_fst.continuousAt))).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod compact).exists_bound_of_continuousOn joint
  obtain ⟨δ,hδ,sub⟩ := Metric.mem_nhds_iff.mp (Icc_mem_nhds ht.1 ht.2)
  have hi (s) (hs : s ∈ Icc a b) : Integrable (F s) (volume.restrict K) :=
    integrable_pair hf (fun y hy => (reg s hs y hy).continuousAt)
  have hti := Ioo_subset_Icc_self ht
  have hi' : Integrable (G t) (volume.restrict K) :=
    integrable_pair hf (fun y hy => D_cont (reg t hti y hy) _)
  have hc : Integrable (fun _ : Point => C) (volume.restrict K) :=
    continuous_const.continuousOn.integrableOn_compact compact
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hδ ?_ (hi t hti) hi'.aestronglyMeasurable ?_ hc ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (hi s hs).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurable] with y hy s hs
    exact hC (s,y) ⟨sub hs,hy⟩
  · filter_upwards [ae_restrict_mem measurable] with y hy s hs
    have s' := sub hs
    have dx := (ode s s').add_const (r • y)
    exact HasDerivAt.const_mul (f y) (((reg s s' y hy).differentiableAt le_rfl).hasFDerivAt.comp_hasDerivAt s dx)

theorem motion (ode : ∀ s ∈ Icc a b, HasDerivAt γ (flow (U (γ s))) s)
    (reg : ∀ s ∈ Icc a b, ∀ y ∈ K, ContDiffAt ℝ 1 U (sample (γ s) r y))
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => moment (γ s) r U) (rate (γ t) r U) t := by
  have ha (s) (hs : s ∈ Icc a b) : ContinuousAt (fun x => flow (U (γ x))) s := by
    have center : ContDiffAt ℝ 1 U (γ s) := by
      simpa only [sample,smul_zero,add_zero] using
        reg s hs 0 (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))
    exact MaterialPath.flow_smooth.continuous.continuousAt.comp
      (center.continuousAt.comp (ode s hs).continuousAt)
  unfold moment rate
  apply HasDerivAt.const_mul
  apply HasDerivAt.sum
  intro i _
  exact motion_pair (A := fun s => flow (U (γ s))) ode ha (dtest _).continuous
    (fun s hs y hy => field_regular (reg s hs y hy) _) ht

end MHDFourCusp.MHD.Divergence.Average
end
#print axioms MHDFourCusp.MHD.Divergence.Average.motion
