import SobolevMollifier
import FatouSquare
import ConvSquare
import LocalSquare

/-!
# Strong convergence on a compact set

For a fixed error tolerance, cut the function off in a neighborhood
of the compact set. All sufficiently small kernels give exactly the
same convolution there. The global square estimate for the cutoff
then supplies the upper bound in the local convergence argument.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] [InnerProductSpace ℝ E] in
theorem continuous_square {K : Set (Point n)} (hK : IsCompact K)
    {v : Point n → E} (hv : Continuous v) : MemLp v 2 (volume.restrict K) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hv.continuousOn
  exact MemLp.of_bound hv.aestronglyMeasurable B
    ((ae_restrict_mem hK.measurableSet).mono hB)

theorem mollify_local {r : ℝ} (hr : 0 < r) (g : Point n → E)
    (hg : ∀ K : Set (Point n), IsCompact K → MemLp g 2 (volume.restrict K))
    (K : Set (Point n)) (hK : IsCompact K) :
    Tendsto (fun i => ∫ x in K, ‖mollify hr i g x - g x‖^2) atTop (𝓝 0) := by
  have loc := (local_square_integrable g hg).1
  refine fatou_square (fun i => mollify hr i g) g
    (fun i => continuous_square hK (mollify_smooth hr i loc).continuous)
    (hg K hK) (ae_restrict_of_ae (mollify_ae hr loc)) ?_
  intro ε hε
  obtain ⟨δ,hδ,f,hf,same,small⟩ := local_square_cut g hg K hK ε hε
  filter_upwards [(radius_tends_to_zero n hr).eventually_lt_const hδ] with i hi
  have eq : (∫ x in K, ‖mollify hr i g x‖^2) = (∫ x in K, ‖mollify hr i f x‖^2) := by
    refine setIntegral_congr_fun hK.measurableSet ?_
    intro x hx
    have agree : mollify hr i g x = mollify hr i f x := by
      apply integral_congr_ae
      refine Eventually.of_forall fun y => ?_
      change kernel hr i y • g (x-y) = kernel hr i y • f (x-y)
      by_cases h : kernel hr i y = 0
      · rw [h,zero_smul,zero_smul]
      rw [same x hx y ((kernel_small hr i h).trans hi)]
    exact congrArg (fun z : E => ‖z‖^2) agree
  rw [eq]
  let φ := smoothingBump n hr i
  exact (convolution_square_integral (φ.normed volume) φ.continuous_normed
    φ.hasCompactSupport_normed φ.nonneg_normed φ.integral_normed f hf K).trans small

end
end Cusp.Cartesian
