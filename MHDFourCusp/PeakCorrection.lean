import MHDFourCusp.PeakIntegrand

/-!
# Estimating the coefficient at the moving minimum
-/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

def shift₀ (i : Family) := SingleBump.shift b₀ ψ q i

def corr (φ : ℝ → State) (i : Family) (x τ : ℝ) :=
  τ * B b₀ φ i x + τ^2 * Q b₀ φ i x

theorem shift_origin (i : Family) : shift₀ i = corr (data 0) i (a₀ i) τ₀ := by
  unfold shift₀ SingleBump.shift
  rw [weight_eq]
  rfl

variable {U V : ℝ → ℝ} (hu : Local U) (hv : Local V)
include hu hv

theorem source_cont (i : Family) (t x : ℝ) :
    Continuous (amplitudeSource b₀ (data (path U V t)) i x) := by
  unfold amplitudeSource
  apply continuous_finset_sum
  intro j _
  apply continuous_finset_sum
  exact fun k _ => continuous_const.mul (overlap_continuous (path_local hu hv t).plane b₀ i j k x)

omit hu hv in
theorem rearrange (i : Family) (φ : ℝ → State) (x τ : ℝ)
    (g : Continuous (amplitudeSource b₀ φ i x))
    (he : initialShift b₀ φ i x + (∫ s in (0:ℝ)..3, amplitudeSource b₀ φ i x s) = V₂ b₀ φ i x) :
    (∫ s in (0:ℝ)..3, localTerm i φ x τ/3 +
       τ^2 * genuine i (background b₀) * amplitudeSource b₀ φ i x s) = corr φ i x τ := by
  have h := ((continuous_const (y := τ^2 * genuine i (background b₀))).mul g).intervalIntegrable (μ := MeasureTheory.volume) 0 3
  rw [intervalIntegral.integral_add intervalIntegrable_const h,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    corr,Q,← he,localTerm]
  ring

theorem kernel_eq (i : Family) (t x τ : ℝ) :
    (∫ s in (0:ℝ)..3, kernel U V i (s,t,x,τ)) = corr (data (path U V t)) i x τ := by
  let φ := data (path U V t)
  have h := path_local hu hv t
  have he := amplitude_integral critical_mem h.plane (by norm_num : (0:ℝ) ≤ 1)
    h.support i x (by norm_num : (8:ℝ)*1/3 ≤ 3)
  exact rearrange i φ x τ (source_cont hu hv i t x) he

theorem correction_bound {R : ℝ} (hR : 0 ≤ R) (i : Family) :
    ∃ K > (0:ℝ), ∀ t x τ, dist (t,x,τ) ((0:ℝ),a₀ i,τ₀) ≤ R →
      |corr (data (path U V t)) i x τ - shift₀ i| ≤
        K * dist (t,x,τ) ((0:ℝ),a₀ i,τ₀) := by
  obtain ⟨K,hK,e⟩ := average_bound (kernel_smooth hu hv i) (0,a₀ i,τ₀) hR
  refine ⟨K,hK,?_⟩
  intro t x τ h
  have g := e (t,x,τ) h
  rw [kernel_eq hu hv,kernel_eq hu hv,path_zero] at g
  rwa [shift_origin]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.shift_origin
#print axioms MHDFourCusp.MHD.General.OnePeak.source_cont
#print axioms MHDFourCusp.MHD.General.OnePeak.rearrange
#print axioms MHDFourCusp.MHD.General.OnePeak.kernel_eq
#print axioms MHDFourCusp.MHD.General.OnePeak.correction_bound
