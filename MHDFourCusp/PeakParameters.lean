import MHDFourCusp.PeakAverage

/-!
# Differentiating the initial data and the actual slope products along the velocity path
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x t : E → ℝ} {U V : ℝ → ℝ}
    (hu : Local U) (hv : Local V) (ht : ContDiff ℝ ∞ t) (hx : ContDiff ℝ ∞ x)
include hu hv ht hx

theorem profile_param (n : ℕ) :
    ContDiff ℝ ∞ (fun z => iteratedDeriv n (data (path U V (t z))) (x z)) := by
  have h {f : ℝ → ℝ} (g : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (iteratedDeriv n f) := by
    induction n with
    | zero => rw [iteratedDeriv_zero]; exact g
    | succ n ih =>
      rw [iteratedDeriv_succ]
      exact (contDiff_infty_iff_deriv.mp ih).2
  have e (z : E) : iteratedDeriv n (data (path U V (t z))) (x z) =
      iteratedDeriv n ψ (x z) • Prescribed.acoustic 1 0 +
      (t z*iteratedDeriv n U (x z)+(t z)^2*iteratedDeriv n V (x z)) • Prescribed.acoustic 0 1 := by
    rw [data,Prescribed.pair_iterated Bump.smooth (path_local hu hv (t z)).smooth,
      Prescribed.pair,Prescribed.acoustic_split,path_iterated hu hv]
  simp_rw [e]
  exact (((h Bump.smooth).comp hx).smul contDiff_const).add
    (((ht.mul ((h hu.smooth).comp hx)).add
      ((ht.pow 2).mul ((h hv.smooth).comp hx))).smul contDiff_const)

theorem value_param : ContDiff ℝ ∞ fun z => data (path U V (t z)) (x z) := by
  simpa only [iteratedDeriv_zero] using profile_param hu hv ht hx 0

theorem deriv_param : ContDiff ℝ ∞ fun z => deriv (data (path U V (t z))) (x z) := by
  simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using profile_param hu hv ht hx 1

theorem projection_param (i : Family) :
    ContDiff ℝ ∞ fun z => projection b₀ (data (path U V (t z))) i (x z) :=
  (magnetosonicRow i (background b₀)).contDiff.comp (value_param hu hv ht hx)

theorem wave_param (i : Family) :
    ContDiff ℝ ∞ fun z => deriv (projection b₀ (data (path U V (t z))) i) (x z) := by
  simp_rw [projection_deriv (path_local hu hv _).plane]
  exact (magnetosonicRow i (background b₀)).contDiff.comp (deriv_param hu hv ht hx)

theorem spacing_param (i : Family) :
    ContDiff ℝ ∞ fun z => B b₀ (data (path U V (t z))) i (x z) := by
  unfold B
  apply ContDiff.neg
  exact ContDiff.sum fun j _ => contDiff_const.mul (projection_param hu hv ht hx j)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.profile_param
#print axioms MHDFourCusp.MHD.General.OnePeak.value_param
#print axioms MHDFourCusp.MHD.General.OnePeak.deriv_param
#print axioms MHDFourCusp.MHD.General.OnePeak.projection_param
#print axioms MHDFourCusp.MHD.General.OnePeak.wave_param
#print axioms MHDFourCusp.MHD.General.OnePeak.spacing_param
