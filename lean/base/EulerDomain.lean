import EulerSymbols

/-!
# A compact graph neighborhood away from vacuum

The only restriction on the base state is positive sound speed.
All graph variables, including the spacing, vary in a genuine ball
around the point with zero spacing and zero transverse slope.
-/
namespace Cusp.Euler
open Cartesian Set Filter
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {κ s : ℝ}

theorem states_open (n : ℕ) : IsOpen (states n) :=
  isOpen_lt continuous_const (proj (n := n) none).continuous

theorem state_segment {u v : State n} (hu : u ∈ states n) (hv : v ∈ states n)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : u + r • (v-u) ∈ states n := by
  change 0 < u none at hu
  change 0 < v none at hv
  change 0 < proj none (u + r • (v-u))
  rw [map_add,map_smul,map_sub,proj_apply,proj_apply,smul_eq_mul]
  obtain ⟨hl,hh⟩ := hr
  by_cases h : u none ≤ v none
  · exact add_pos_of_pos_of_nonneg hu (mul_nonneg hl (sub_nonneg.mpr h))
  · have h₁ := mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr (le_of_not_ge h))
    linarith only [h₁,hv]

theorem graph_ball (u : State n) (hu : u ∈ states n) :
    ∃ K : Set (Frame.Q (Fin n) (State n)), IsCompact K ∧ Convex ℝ K ∧
      (u,(0,0),0,0) ∈ interior K ∧ Prod.fst '' K ⊆ states n := by
  let q : Frame.Q (Fin n) (State n) := (u,(0,0),0,0)
  have mem : Prod.fst ⁻¹' states n ∈ 𝓝 q :=
    ((states_open n).preimage continuous_fst).mem_nhds hu
  obtain ⟨r,hr,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp mem
  exact ⟨Metric.closedBall q r, isCompact_closedBall q r, convex_closedBall q r,
    mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr),image_subset_iff.mpr h⟩

end
end Cusp.Euler
