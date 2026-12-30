import MHDFourCusp.GeneralReference
import MHDFourCusp.HigherReference

/-!
# Cartesian jets throughout the interior of the general plane roof
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {N P k j n : ℕ} {β ε θ r B L c A C : ℝ} {K : Set State}
  {φ : ℝ → State} {d : PlaneBounds} {R G T : ℝ → ℝ} {τ : Family → ℝ}
  {z : Point} {w : PlaneRays.Profile}

variable {U : PlaneRays.Profile}

theorem below_closed {p : PlaneFlow.Point}
    (hp : PlaneFlow.Below (lowered G (ε^50/2)) p) : Buffered G ε p :=
  ⟨hp.1,(le_sub_iff_add_le.mp hp.2.le)⟩

theorem physical (h : Patch β φ ε T U) (hz : PlaneFlow.Below T (planeProj z)) :
    ContDiffAt ℝ ∞ (planeLift U) z ∧ SolvesAt (planeLift U) z ∧
      SpatialBound (planeLift U) z (RegularCost.size U (planeProj z)) := by
  have hU := h.2.2.2.1 (planeProj z) hz
  have hf : fderiv ℝ (planeLift U) z = (fderiv ℝ U (planeProj z)).comp planeProj := by
    rw [planeLift,fderiv_comp z hU.diff planeProj.differentiableAt,planeProj.fderiv]
  refine ⟨(h.2.2.2.2 _ hz).self_of_nhds.comp z planeProj.contDiff.contDiffAt,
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

theorem ambient (h : Patch β φ ε T U) (hz : PlaneFlow.Below T (planeProj z)) :
    ∀ᶠ y in 𝓝 z, SolvesAt (planeLift U) y := by
  have hU := h.2.2.2.1 (planeProj z) hz
  have hv := hU.diff.continuousAt.preimage_mem_nhds (domain_open.mem_nhds hU.admissible.1)
  have hg := planeProj.continuous.continuousAt (x := z) |>.tendsto
  filter_upwards [hg.eventually hU.ambient,hg.eventually (h.2.2.2.2 _ hz),hg hv] with y hy hs hw
  have hf : fderiv ℝ (planeLift U) y = (fderiv ℝ U (planeProj y)).comp planeProj := by
    rw [planeLift,fderiv_comp y (hs.differentiableAt (by simp)) planeProj.differentiableAt,
      planeProj.fderiv]
  refine ⟨hw,?_⟩
  simp only [residual,Divergence.dt,Divergence.spatial,Divergence.dx,hf,
    ContinuousLinearMap.comp_apply,planeProj_time,planeProj_long,planeProj_trans]
  rw [Fin.sum_univ_succ]
  simp [hy,planeLift,longitudinal]

theorem projected_norm (i : ℕ) (h : Patch β φ ε T U)
    (hz : PlaneFlow.Below T (planeProj z)) :
    ‖iteratedFDeriv ℝ i (planeLift U) z‖ ≤ ‖iteratedFDeriv ℝ i U (planeProj z)‖ := by
  let S := {p | ContDiffAt ℝ ∞ U p}
  have hs : S ∈ 𝓝 (planeProj z) := h.2.2.2.2 _ hz
  obtain ⟨s,hs',ho,hx⟩ := mem_nhds_iff.mp hs
  have hd : ContDiffOn ℝ ∞ U s := fun y hy =>
    (show ContDiffAt ℝ ∞ U y from hs' hy).contDiffWithinAt
  have hg := ho.preimage planeProj.continuous
  have he := planeProj.iteratedFDerivWithin_comp_right (i := i) hd ho.uniqueDiffOn
    hg.uniqueDiffOn hx (WithTop.coe_le_coe.mpr (le_top : (i : ℕ∞) ≤ ⊤))
  rw [iteratedFDerivWithin_of_isOpen i hg (show z ∈ planeProj ⁻¹' s from hx),
    iteratedFDerivWithin_of_isOpen i ho hx] at he
  rw [planeLift,he]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) planeProj_norm

theorem buffered (hr : Interior ε G R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => Buffered G ε (planeProj z)) :=
  fun s hs y hy => below_closed (hr.below ht s hs y hy)

theorem lift_smooth (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => ContDiffAt ℝ ∞ (planeLift w) z) :=
  fun s hs y hy => (physical g.regular (g.present _ (buffered hr ht s hs y hy))).1

theorem lift_spatial (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => SpatialBound (planeLift w) z (majorant ε B τ (clock z))) := by
  intro s hs y hy i
  have h := buffered hr ht s hs y hy
  exact ((physical g.regular (g.present _ h)).2.2 i).trans (g.state _ h).gradient

theorem lift_jets (g : General.Reference N n β φ ε B L d τ G T w)
    (hr : Interior ε G R) (ht : θ ∈ Icc (0:ℝ) 1) :
    under R θ (fun z => ∀ j ≤ N+1, ∀ α : Word j,
      ‖spaceJet α (planeLift w) z‖ ≤ L*(ε^(102*(N+1)))⁻¹) := by
  intro s hs y hy j hj α
  have hz := buffered hr ht s hs y hy
  have hh := g.state _ hz
  have he := g.amplitude.1
  have hL := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hh.small) he
  refine ((spaceJet_le_iterated α (lift_smooth g hr ht s hs y hy)).trans
    (projected_norm j g.regular (g.present _ hz))).trans ?_
  exact (hh.high _ hj).trans (mul_le_mul_of_nonneg_left
    (inv_anti₀ (pow_pos he _) (pow_le_pow_of_le_one he.le g.amplitude.2.le (by omega))) hL)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.below_closed
#print axioms MHDFourCusp.MHD.General.Comparison.physical
#print axioms MHDFourCusp.MHD.General.Comparison.ambient
#print axioms MHDFourCusp.MHD.General.Comparison.projected_norm
#print axioms MHDFourCusp.MHD.General.Comparison.buffered
#print axioms MHDFourCusp.MHD.General.Comparison.lift_smooth
#print axioms MHDFourCusp.MHD.General.Comparison.lift_spatial
#print axioms MHDFourCusp.MHD.General.Comparison.lift_jets
