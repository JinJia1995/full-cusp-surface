import MHDFourCusp.TiltedMovingSoftWindowLow

/-!
# The full entry energy controls all shortened energies
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
open Cusp Set Filter Topology
open PressureRows (D dy db Axis)
open PressureEnergy (Box event totalDiv)
open LowerMaterial
open Divergence (dt)
open Recovery.Product
open Higher (plainSize plainDensity plainRaw)
open scoped ContDiff
open MaterialShrink (energyUnits normalUnits smooth_on_slice energyUnits_lower normalUnits_upper)
open PressureEnergy (Space)
open MeasureTheory

variable {k : Cut} {b : Box} {x : Point} {s ε M L u : ℝ} {n : ℕ}

theorem AtPoint.lower_le (h : k.AtPoint ε M L x) (hn : n+1 ≤ k.N) (hu : 0 ≤ u) :
    k.lowerDensity n u x ≤ k.density u x := by
  unfold lowerDensity density
  refine add_le_add (le_trans ?_ (le_add_of_nonneg_right ?_)) ?_
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun _ h => lower_mem hn h)
      (fun α _ _ => mul_nonneg (Real.rpow_nonneg hu _) (h.lower_nonneg α))
  · exact Finset.sum_nonneg fun α _ => mul_nonneg (Real.rpow_nonneg hu _) (h.top_nonneg α)
  · exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ h => Finset.mem_union_left _ (lower_mem hn h))
      (fun α _ _ => mul_nonneg (Real.rpow_nonneg hu _) (h.companion_nonneg α))

theorem Regular.lower_entry {N : ℕ} {μ : ℝ → ℝ} (h : k.Regular b)
    (hn : n+1 ≤ k.N) (hp : 0 < μ b.start)
    (point : ∀ z ∈ Icc b.lo b.hi, k.AtPoint ε M L (event b.start z)) :
    k.lowerEnergy b n (lowerScale N n (μ b.start) μ) b.start ≤ k.energy b μ b.start := by
  have hs := left_mem_Icc.mpr b.time
  rw [← h.lower_mass hn _ hs,← h.energy_eq μ hs,lowerScale,Higher.entry _ hp]
  apply setIntegral_mono_on ((h.lower_joint hn _).integrable hs)
    ((h.density_joint _).integrable hs) measurableSet_Icc
  intro z hz
  exact mul_le_mul_of_nonneg_left ((point z hz).lower_le hn hp.le) (sq_nonneg _)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Cut
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.AtPoint.lower_le
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Cut.Regular.lower_entry
