import MHDFourCusp.GeneralPhysicalVariation

/-!
# Nonzero rays in every compatible open ball and in the support subspace
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology MeasureTheory
open PressureEnergy (Space)
open scoped ContDiff InnerProductSpace
variable {N : ℕ} {D : ℝ}
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1150

theorem crossWave_ray (hN : 2 ≤ N) :
    ∃ Z : H N, ∀ a : ℝ, a • Z ∈ supported N 2 ∧
      representative (embed N (a • Z)) = a • crossWave ∧ (0 < a → a • Z ≠ 0) := by
  obtain ⟨Z,⟨hs,he,_⟩,_⟩ := supported_test hN (D := 2) crossWave_smooth crossWave_periodic
    (fun z hz => crossWave_supported z ((by norm_num : (1:ℝ) < 2).trans hz)) crossWave_div
  refine ⟨Z,fun a => ?_⟩
  have scale (r : ℝ) : representative (embed N (r • Z)) = r • crossWave := by
    rw [representative_smul hN,he]
  refine ⟨(supported N 2).smul_mem a hs,scale a,?_⟩
  intro ha zero
  have eq : a • crossWave = (0 : Space → State) := by
    rw [← scale,zero,← zero_smul ℝ Z,scale,zero_smul]
  have lt := (wave_changes 0 ha 0).1
  have hz (z : Space) : a • crossWave z = 0 := congrFun eq z
  simp only [hz,zero_add,lt_self_iff_false] at lt

theorem small_crossWave (hN : 2 ≤ N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ ∃ Z ∈ Metric.ball (0 : H N) δ,
      Z ≠ 0 ∧ Z ∈ supported N 2 ∧ representative (embed N Z) = a • crossWave := by
  obtain ⟨Z,scale⟩ := crossWave_ray hN
  filter_upwards [self_mem_nhdsWithin,small_ray Z hδ] with a ha small
  exact ⟨ha,a • Z,small,(scale a).2.2 ha,(scale a).1,(scale a).2.1⟩

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.crossWave_ray
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.small_crossWave
