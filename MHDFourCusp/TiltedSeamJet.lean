import MHDFourCusp.TiltedVectorGraph

/-! Matching the value trace at a spacelike cut determines the full first
jet of the physical solution there. One does not need equality on an open
space-time overlap to paste a solution across the cut. -/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphVector
open Cusp FullShear Set Filter
open Divergence (Point Field dt dx spatial SolvesAt)
open scoped ContDiff Topology

private theorem seam_space_dx (j : Fin 3) :
    Cartesian.spaceProj 2 (dx j) = Pi.single j (1 : ℝ) := by
  rw [show dx j = Cartesian.e (some j) from rfl, ← Cartesian.spatial_single,
    Cartesian.spaceProj_spatial]

private theorem seam_space_dt : Cartesian.spaceProj 2 dt = 0 := by
  funext j
  simp [Cartesian.spaceProj,dt,Cartesian.e]

private theorem normal_injective {K : Set State} {u : State} {h : Slope}
    (hSafe : Safe K) (hu : u ∈ K) (hSlope : slopeSize h ≤ 9/16) :
    Function.Injective (normal (Aug.pair u (embedSlope h))) :=
  Aug.clock_injective (pair_mem hSafe hu hSlope)

theorem seam_jet {R : Space → ℝ} {U V : Field} {x : Space} {K : Set State}
    (hR : ContDiff ℝ ∞ R) (hu : DifferentiableAt ℝ U (event (R x) x))
    (hv : DifferentiableAt ℝ V (event (R x) x))
    (eu : SolvesAt U (event (R x) x)) (ev : SolvesAt V (event (R x) x))
    (hSafe : Safe K) (hK : U (event (R x) x) ∈ K)
    (hSlope : slopeSize (grad R x) ≤ 9/16)
    (htrace : (fun y => U (event (R y) y)) =ᶠ[𝓝 x]
      (fun y => V (event (R y) y))) :
    fderiv ℝ U (event (R x) x) = fderiv ℝ V (event (R x) x) := by
  let z := event 0 x
  let p := event (R x) x
  have hz : Cartesian.spaceProj 2 z = x := by
    simp [z, event, Cartesian.spaceProj_spatial]
  have hp : shift R z = p := by simp [z,p]
  have hu' : DifferentiableAt ℝ U (shift R z) := hp.symm ▸ hu
  have hv' : DifferentiableAt ℝ V (shift R z) := hp.symm ▸ hv
  have heq : U p = V p := htrace.eq_of_nhds
  have htr (j : Fin 3) : spatial (U ∘ shift R) z j = spatial (V ∘ shift R) z j := by
    let L := Cartesian.spatial 2
    have ex (y : Space) : shift R (L y) = event (R y) y := by
      have ey : L y = event 0 y := by simp [L,event]
      rw [ey,shift_event,zero_add]
    have et : ((U ∘ shift R) ∘ L) =ᶠ[𝓝 x] ((V ∘ shift R) ∘ L) := by
      filter_upwards [htrace] with y hy
      simpa only [Function.comp_apply,ex] using hy
    have e : L x = z := by simp [L,z,event]
    have gu := ((hu'.comp z ((shift_smooth hR).differentiable (by simp) z)).hasFDerivAt)
    have gv := ((hv'.comp z ((shift_smooth hR).differentiable (by simp) z)).hasFDerivAt)
    rw [← e] at gu gv
    have du := (gu.comp x L.hasFDerivAt).fderiv
    have dv := (gv.comp x L.hasFDerivAt).fderiv
    rw [e] at du dv
    have ee := congrArg (fun m : Space →L[ℝ] State => m (Pi.single j 1))
      (du.symm.trans (et.fderiv_eq.trans dv))
    simpa only [ContinuousLinearMap.comp_apply, Cartesian.spatial_single,spatial,dx,L] using ee
  let w := Aug.pair (U p) (embedSlope (grad R x))
  have wphys : Aug.physical w = U (shift R z) := by simp [w,hp]
  have wphys' : Aug.physical w = V (shift R z) := by simpa [w,hp] using heq
  have wpass : tilt (Aug.passive w) = grad R (Cartesian.spaceProj 2 z) := by simp [w,hz]
  have eU := (pull_residual hR hu' wphys wpass).trans (show
    residual (U (shift R z)) (fderiv ℝ U (shift R z) dt) (spatial U (shift R z)) = 0 by
      rw [hp]; exact eu.2)
  have eV := (pull_residual hR hv' wphys' wpass).trans (show
    residual (V (shift R z)) (fderiv ℝ V (shift R z) dt) (spatial V (shift R z)) = 0 by
      rw [hp]; exact ev.2)
  have et : fderiv ℝ (U ∘ shift R) z dt = fderiv ℝ (V ∘ shift R) z dt := by
    apply normal_injective hSafe hK hSlope
    change normal w _ = normal w _
    rw [hp, ← heq] at eV
    rw [hp,show spatial (U ∘ shift R) z = spatial (V ∘ shift R) z from funext htr] at eU
    unfold residual at eU eV
    exact add_right_cancel (eU.trans eV.symm)
  have et' : fderiv ℝ U p dt = fderiv ℝ V p dt := by
    simpa only [shift_deriv hR hu',shift_deriv hR hv',seam_space_dt,map_zero,zero_smul,add_zero,hp] using et
  have ex' (j : Fin 3) : fderiv ℝ U p (dx j) = fderiv ℝ V p (dx j) := by
    have h := htr j
    simp only [spatial,shift_deriv hR hu',shift_deriv hR hv',hp,et'] at h
    exact add_right_cancel h
  apply ContinuousLinearMap.ext
  intro v
  have hvb : ∑ j : Option (Fin 3), v j • Cartesian.e j = v := by
    funext i
    simp [Cartesian.e,Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  rw [← hvb]
  simp only [map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro j _
  cases j with
  | none => rw [← dt,et']
  | some j => rw [← dx,ex']

end MHDFourCusp.MHD.GraphVector

#print axioms MHDFourCusp.MHD.GraphVector.seam_jet
