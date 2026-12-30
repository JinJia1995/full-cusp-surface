import MHDFourCusp.GeneralRegionalCosts
import MHDFourCusp.GeneralProfile
import MHDFourCusp.PlaneUniqueness

/-!
# Exact nonlinear constant exterior for general backgrounds

On a backward cone away from the support, compare with the physical
constant solution by the uniqueness theorem using only its rays.
No state range, support of the solution or fixed-time solution family
is assumed of the development being estimated.
-/

set_option autoImplicit false
set_option maxHeartbeats 410000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneEquations (Point SolutionAt)
open PlaneFlow (Slope Below)
open PlaneRays (Background Profile)
open scoped ContDiff

variable {T : ℝ → ℝ} {U : Profile} {φ : ℝ → State} {b ε D r : ℝ}

theorem constant_background (hb : b ∈ fields) (ht : Slope T) :
    Background T (fun _ => background b) b {background b} := by
  refine ⟨ht,?_,fun _ _ => Eventually.of_forall fun _ => contDiffAt_const,
    fun _ _ => rfl,fun i _ _ => zone_speed i (background_mem hb)⟩
  intro z _
  refine ⟨contDiffAt_const,background_oblique hb,
    Eventually.of_forall fun _ => background_plane b,Eventually.of_forall fun _ => ?_⟩
  simp only [fderiv_const,Pi.zero_apply,ContinuousLinearMap.zero_apply]
  rw [← PlaneBlock.read_symbol (background_plane b) PlaneBlock.tangent.zero_mem]
  simp only [map_zero,add_zero]

theorem constant_tail (hb : b ∈ fields) (hs : ∀ x, D < |x| → φ x = 0)
    (ht : Slope T) (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (hu : ∀ p, Below T p → SolutionAt b U p)
    {z : Point} (hz : Below T z) (hx : D + 2*z.1 < |z.2|) : U z = background b := by
  symm
  refine (constant_background hb ht).agree_of_physical ht hu hz hz ?_
  intro x hy
  have h₁ : |x-z.2| ≤ 2*(z.1-0) := hy.2
  have h₂ := abs_sub_le z.2 x 0
  rw [sub_zero,sub_zero,abs_sub_comm z.2 x] at h₂
  have h₃ : D < |x| := by linarith only [hx,h₁,h₂]
  rw [h₀,data,hs _ h₃,smul_zero,add_zero]

theorem thin_layer (hb : b ∈ fields) (hs : ∀ x, D < |x| → φ x = 0)
    (ht : Slope T) (hT : ∀ x, 0 < T x) (h₀ : ∀ x, U (0,x) = data b φ ε x)
    (hu : ∀ p, Below T p → SolutionAt b U p) (hr : 0 < r)
    (hi : ∀ x, ‖data b φ ε x - background b‖ < r) :
    ∃ q > (0:ℝ), ∀ z, Below T z → z.1 < q → ‖U z - background b‖ < r := by
  let V := {p : Point | ‖U p - background b‖ < r}
  have hh : {(0:ℝ)} ×ˢ Icc (-(D+2)) (D+2) ⊆ interior V := by
    rintro ⟨s,x⟩ ⟨h,_⟩
    change s = 0 at h
    subst s
    have hc := ((hu (0,x) ⟨le_rfl,hT x⟩).diff.continuousAt.sub
      (continuousAt_const (y := background b))).norm
    have he : ‖U (0,x) - background b‖ < r := by rw [h₀]; exact hi x
    exact mem_interior_iff_mem_nhds.mpr (hc.tendsto.eventually (gt_mem_nhds he))
  obtain ⟨u,v,hu',_,hu₀,hv,hsub⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hh
  obtain ⟨d,hd,hdu⟩ := (nhds_basis_Ioo_pos (0:ℝ)).mem_iff.mp
    (hu'.mem_nhds (hu₀ (mem_singleton _)))
  refine ⟨min d 1,lt_min hd zero_lt_one,?_⟩
  intro z hz ht'
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  by_cases hx : |z.2| ≤ D+2
  · exact (show z ∈ V from interior_subset
      (hsub ⟨hdu ⟨by linarith only [hz.1,hd],by simpa using h₁⟩,hv (abs_le.mp hx)⟩))
  · rw [constant_tail hb hs ht h₀ hu hz (by linarith),sub_self,norm_zero]
    exact hr

end MHDFourCusp.MHD.General
end

#print axioms MHDFourCusp.MHD.General.constant_tail
