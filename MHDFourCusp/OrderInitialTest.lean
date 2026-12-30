import MHDFourCusp.OrderLocalCompression

/-!
# Unique strict compression minima at the prescribed labels
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

variable {I : Family → Set ℝ} {a : Family → ℝ} {i j : Family} {x : ℝ}
variable (l : Layout I a)
variable (b : Fixed) (α : Family → ℝ)

theorem cross_lower {r : ℝ} (h : -10 < r ∧ r < 5/6) (t : ℝ) :
    -(5/6) < r * slope t := by
  obtain ⟨hl,hu⟩ := slope_range t
  rcases le_total 0 r with hp|hn
  · linarith only [h.2,mul_le_mul_of_nonneg_left hl hp]
  · linarith only [h.1,mul_le_mul_of_nonpos_left hu hn]

variable (ha : ∀ i, Band (α i))

include ha in
theorem Layout.strict (i : Family) (x : ℝ) (hx : x ≠ a i) :
    compression (background 1) (l.profile b α) i (a i) <
      compression (background 1) (l.profile b α) i x := by
  rw [l.compression_center]
  by_cases inside : x ∈ ⋃ k, I k
  · obtain ⟨k,hk⟩ := mem_iUnion.mp inside
    rw [(l.compression_here b α i hk).eq_of_nhds]
    rcases eq_or_ne k i with rfl|hne
    · rw [response_self,← mul_neg_one]
      apply mul_lt_mul_of_pos_left _ (one_div_pos.mpr (ha k).pos)
      exact slope_strict (mul_ne_zero (inv_ne_zero (l.pos k).ne') (sub_ne_zero.mpr hx))
    · exact (neg_lt_neg (ha i).reciprocal.1).trans
        (cross_lower (response_other b hne (ha k)) _)
  rw [l.compression_off b α i inside]
  exact neg_lt_zero.mpr (one_div_pos.mpr (ha i).pos)

include ha in
theorem Layout.rate_eq (i : Family) :
    rate 1 (l.profile b α) i = 1 / α i := by
  rw [rate_at (a := a) i (l.strict b α ha i),l.compression_center,neg_neg]

include ha in
theorem Layout.arrival_eq : arrival 1 (l.profile b α) = α := by
  ext i
  rw [arrival,l.rate_eq b α ha,one_div_one_div]

include ha in
theorem Layout.curvature (i : Family) :
    0 < deriv (deriv (compression (background 1) (l.profile b α) i)) (a i) := by
  rw [l.second_center]
  have := (ha i).pos
  have := l.pos i
  positivity

include ha in
theorem Layout.initial : InitialTest (background 1) (l.profile b α) a α := by
  have h := test one_mem_fields (l.plane b α)
    (fun i => by rw [l.rate_eq b α ha]; exact one_div_pos.mpr (ha i).pos)
    (l.strict b α ha) (l.curvature b α ha)
    (fun i j hij => by rw [l.arrival_eq b α ha]; exact gap hij (ha i) (ha j))
  rwa [l.arrival_eq b α ha] at h

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.cross_lower
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.strict
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.rate_eq
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.arrival_eq
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.curvature
#print axioms MHDFourCusp.MHD.General.Prescribed.Layout.initial
