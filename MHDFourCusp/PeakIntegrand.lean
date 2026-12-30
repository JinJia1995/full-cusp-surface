import MHDFourCusp.PeakParameters

/-!
# A smooth integrand giving the full bounded time correction
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def localTerm (i : Family) (φ : ℝ → State) (x τ : ℝ) :=
  τ * B b₀ φ i x + τ^2 * (genuine i (background b₀) * initialShift b₀ φ i x +
    fderiv ℝ (genuine i) (background b₀) (column i (background b₀)) *
      projection b₀ φ i x * deriv (projection b₀ φ i) x)

def kernel (U V : ℝ → ℝ) (i : Family) (z : ℝ × Args) :=
  let φ := data (path U V z.2.1)
  localTerm i φ z.2.2.1 z.2.2.2 / 3 +
    z.2.2.2^2 * genuine i (background b₀) * amplitudeSource b₀ φ i z.2.2.1 z.1

variable {U V : ℝ → ℝ} (hu : Local U) (hv : Local V)
include hu hv

theorem source_smooth (i : Family) :
    ContDiff ℝ ∞ fun z : ℝ × Args =>
      amplitudeSource b₀ (data (path U V z.2.1)) i z.2.2.1 z.1 := by
  have wave (j : Family) :
      ContDiff ℝ ∞ fun z : ℝ × Args => deriv (projection b₀ (data (path U V z.2.1)) j)
        (z.2.2.1+(c b₀ i-c b₀ j)*z.1) :=
    wave_param hu hv (by fun_prop) (by fun_prop) j
  unfold amplitudeSource
  simp_rw [overlap_eq]
  apply ContDiff.sum
  intro j _
  apply ContDiff.sum
  exact fun k _ => contDiff_const.mul ((wave j).mul (wave k))

theorem local_smooth (i : Family) :
    ContDiff ℝ ∞ fun z : ℝ × Args =>
      localTerm i (data (path U V z.2.1)) z.2.2.1 z.2.2.2 := by
  have t : ContDiff ℝ ∞ (fun z : ℝ × Args => z.2.1) := by fun_prop
  have x : ContDiff ℝ ∞ (fun z : ℝ × Args => z.2.2.1) := by fun_prop
  have τ : ContDiff ℝ ∞ (fun z : ℝ × Args => z.2.2.2) := by fun_prop
  have shift : ContDiff ℝ ∞ fun z : ℝ × Args =>
      initialShift b₀ (data (path U V z.2.1)) i z.2.2.1 :=
    ((fderiv ℝ (magnetosonicRow i) (background b₀)).contDiff.comp
      (value_param hu hv t x)).clm_apply (deriv_param hu hv t x)
  exact (τ.mul (spacing_param hu hv t x i)).add ((τ.pow 2).mul
    ((contDiff_const.mul shift).add ((contDiff_const.mul
      (projection_param hu hv t x i)).mul (wave_param hu hv t x i))))

theorem kernel_smooth (i : Family) : ContDiff ℝ ∞ (kernel U V i) := by
  have τ : ContDiff ℝ ∞ (fun z : ℝ × Args => z.2.2.2) := by fun_prop
  exact ((local_smooth hu hv i).div_const 3).add
    (((τ.pow 2).mul contDiff_const).mul (source_smooth hu hv i))

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.source_smooth
#print axioms MHDFourCusp.MHD.General.OnePeak.local_smooth
#print axioms MHDFourCusp.MHD.General.OnePeak.kernel_smooth
