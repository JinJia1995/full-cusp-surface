import MHDFourCusp.FieldCell

/-!
# Changing variables and eliminating the part of each integral beyond the support
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

/-- Δ_k/Δ_j for the two interacting columns. -/
def rayRatio (i j k : Family) := Δ b₀ i k / Δ b₀ i j

def normCross (i j k : Family) :=
  crossing ψ q b₀ i j k / (Bump.m * ψ q)

variable {i j k : Family}

theorem integral_tail (l : ℝ) :
    (∫ t in Ioi (0:ℝ), integrand l (q+t)) = ∫ x in q..1, integrand l x := by
  have add := (measurePreserving_add_left volume q).setIntegral_preimage_emb
    (Homeomorph.addLeft q).measurableEmbedding (integrand l) (Ioi q)
  have he : (fun t => q+t) ⁻¹' Ioi q = Ioi (0:ℝ) := by ext; simp
  rw [he] at add
  rw [add,intervalIntegral.integral_of_le Bump.q_lt_one.le]
  refine setIntegral_eq_of_subset_of_forall_diff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self ?_
  rintro x ⟨hx,hn⟩
  rw [integrand,height_zero (le_of_not_gt fun h => hn ⟨hx,h.le⟩),zero_mul]

theorem integral_cross (hd : 0 < Δ b₀ i j) (k : Family) :
    normCross i j k =
      (∫ x in q..1, integrand (rayRatio i j k) x)/(Bump.m * ψ q * Δ b₀ i j) := by
  have e (t : ℝ) : deriv ψ (q+Δ b₀ i j*t) * deriv ψ (q+Δ b₀ i k*t) =
      integrand (rayRatio i j k) (q+Δ b₀ i j*t) := by
    rw [integrand,sample,add_sub_cancel_left,rayRatio,← mul_assoc,div_mul_cancel₀ _ hd.ne',
      heightSlope,heightSlope,neg_mul_neg]
  unfold normCross crossing
  simp_rw [e]
  rw [integral_comp_mul_left_Ioi (fun t => integrand (rayRatio i j k) (q+t)) 0 hd,
    mul_zero,smul_eq_mul,integral_tail]
  ring

def sumSide (i j k : Family) (s : ℕ) :=
  weightedSum (rayRatio i j k) s / (Bump.m * ψ q * Δ b₀ i j)

theorem integral_bracket (hd : 0 < Δ b₀ i j)
    (hl : rayRatio i j k ∈ Icc (-1:ℝ) 1) :
    sumSide i j k 1 ≤ normCross i j k ∧ normCross i j k ≤ sumSide i j k 0 := by
  have h := mul_nonneg (mul_nonneg Bump.m_pos.le (bump_nonnegative q)) hd.le
  rw [integral_cross hd]
  exact ⟨div_le_div_of_nonneg_right (bracket hl).1 h,
    div_le_div_of_nonneg_right (bracket hl).2 h⟩

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.integral_tail
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_cross
#print axioms MHDFourCusp.MHD.General.SingleBump.integral_bracket
