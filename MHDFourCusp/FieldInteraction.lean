import MHDFourCusp.FieldParameter

/-!
# Varying the magnetic field inside the crossing integral
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {f : ℝ → ℝ} {φ : ℝ → State}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields) (h : PlaneProfile φ)
include hf hb h

/-- The two variables are the crossing time and the field coordinate. -/
theorem along_ray (i j : Family) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => deriv (projection (f p.2) φ j)
      (a + (c (f p.2) i - c (f p.2) j) * p.1)) := by
  simp_rw [projection_deriv h]
  have hf' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.2) := hf.comp contDiff_snd
  have hb' (p : ℝ × ℝ) : f p.2 ∈ fields := hb p.2
  have row := rest_parameter hf' hb' (magnetosonicRow_smooth j)
  have ray := (speed_parameter hf' hb' i).sub (speed_parameter hf' hb' j)
  exact row.clm_apply ((contDiff_infty_iff_deriv.mp h.1).2.comp
    (contDiff_const.add (ray.mul contDiff_fst)))

theorem source_parameter (i : Family) (a : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ => amplitudeSource (f p.2) φ i a p.1) := by
  unfold amplitudeSource
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  intro k _
  have hf' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.2) := hf.comp contDiff_snd
  have hp := rest_parameter hf' (fun p => hb p.2) (PlaneEquations.pair_smooth i j k)
  simp_rw [overlap_eq]
  exact hp.mul ((along_ray hf hb h i j a).mul (along_ray hf hb h i k a))

theorem V₂_parameter (i : Family) (a : ℝ) :
    ContDiff ℝ ∞ fun x => V₂ (f x) φ i a := by
  obtain ⟨D,hd,supp⟩ := support_radius h
  let F := fun p : ℝ × ℝ => amplitudeSource (f p.2) φ i a p.1
  have eq : (fun x => V₂ (f x) φ i a) = fun x =>
      initialShift (f x) φ i a + PlaneFlow.primitive F (8*D/3,x) :=
    funext fun x => (amplitude_integral (hb x) h hd.le supp i a le_rfl).symm
  rw [eq]
  refine ContDiff.add ?_ (contDiff_infty.mpr fun n => ?_)
  · have H := rest_parameter hf hb (H := fderiv ℝ (magnetosonicRow i))
      (fun hu => (magnetosonicRow_smooth i hu).fderiv_right (m := ∞) (by simp))
    exact (H.clm_apply contDiff_const).clm_apply contDiff_const
  · have hF : ContDiff ℝ n F := contDiff_infty.mp (source_parameter hf hb h i a) n
    exact (PlaneFlow.smooth_primitive hF).comp (contDiff_const.prodMk contDiff_id)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.along_ray
#print axioms MHDFourCusp.MHD.General.SingleBump.source_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.V₂_parameter
