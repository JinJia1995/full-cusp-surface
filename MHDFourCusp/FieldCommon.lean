import MHDFourCusp.FieldBound

/-!
# Uniform control of the displacement from the critical field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] [CompactSpace I] {V : I → ℝ → ℝ} {q : I → ℝ}
    {D : ℝ}
    (h : ∀ s, Shape (V s) (q s))
    (hj : ∀ n, Continuous (jet (fun s => (h s).plane) n))
    (hs : ∀ s y, D < |y| → pulse (V s) y = 0)
include h hj hs

theorem common_slope :
    ∃ L > (0:ℝ), ∀ s b, b ∈ fields →
      |displacement (V s) (q s) b - ν (V s) (q s)| ≤ L*|b-b₀| := by
  obtain ⟨f,hf,hb,eq⟩ := critical_coordinate
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp eq
  have at₀ : f b₀ = b₀ := eq.eq_of_nhds
  obtain ⟨A,bound⟩ := ((displacement_jets h hj hs hf hb).uniform
    (S := fields) isCompact_Icc (convex_Icc _ _)).exists
  obtain ⟨M,hm,all⟩ := common_bound h hj hs
  refine ⟨max A (2*M/r),lt_of_lt_of_le (by positivity) (le_max_right _ _),?_⟩
  intro s b mem
  by_cases lt : |b-b₀| < r
  · have e : f b = b := near (by rwa [Real.dist_eq])
    have t := (bound s).diff b mem b₀ critical_mem
    rw [e,at₀] at t
    exact t.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))
  · have aux := (abs_sub _ _).trans (add_le_add ((all s).2 b mem)
      ((all s).2 b₀ critical_mem))
    refine aux.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
      (le_max_right A (2*M/r)) (abs_nonneg _)))
    calc
      M+M = 2*M/r*r := by rw [div_mul_cancel₀ _ hr.ne']; ring
      _ ≤ 2*M/r*|b-b₀| := mul_le_mul_of_nonneg_left (le_of_not_gt lt) (by positivity)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.common_slope
