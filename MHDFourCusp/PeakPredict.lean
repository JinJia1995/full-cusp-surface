import MHDFourCusp.PeakNearTimes
import MHDFourCusp.PeakClassify

/-!
# Cancellation of the correction in opposite-direction time differences
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice Expansion)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {T : SurfaceData} {y : Family → FullCover.Angles} {U : ℝ → ℝ}
    {ε η δ h : ℝ} {r : Rank}

def defect (T : SurfaceData) (y : Family → FullCover.Angles) :=
  (T rightFast (y rightFast)-T leftFast (y leftFast))/fast b₀ -
  (T rightSlow (y rightSlow)-T leftSlow (y leftSlow))/slow b₀

theorem fast_shift : shift₀ leftFast = shift₀ rightFast := bump.shift_fast critical_mem rfl
theorem slow_shift : shift₀ leftSlow = shift₀ rightSlow := bump.shift_slow critical_mem rfl

theorem predicted_balance (U : ℝ → ℝ) (ε : ℝ) : Balanced (prediction U ε) := by
  have hf := (fast_pos critical_mem).ne'
  have hs := (slow_pos critical_mem).ne'
  simp only [Balanced,prediction,fast_shift,slow_shift,add_sub_add_right_eq_sub,
    add_sub_add_left_eq_sub,first,response,a₀,μ,Family.branch,Family.sign]
  norm_num
  simp only [div_eq_mul_inv]
  linear_combination
    Hc * (deriv U q - deriv U (-q)) * (peak^2)⁻¹ * ε⁻¹ *
      ((mul_inv_cancel₀ hf) - (mul_inv_cancel₀ hs))

theorem NearTimes.pair (p : NearTimes U ε η δ T) (i j : Family) (z w : FullCover.Angles) :
    |(T j w - T i z) - (prediction U ε j - prediction U ε i)| < 2*δ := by
  apply abs_lt.mpr
  constructor <;> linarith only [abs_lt.mp (p.1 i z),abs_lt.mp (p.1 j w)]

theorem NearTimes.relation (p : NearTimes U ε η δ T) (y : Family → FullCover.Angles) :
    |defect T y| < 2*δ/fast b₀ + 2*δ/slow b₀ := by
  let d := prediction U ε
  have e : (d rightFast-d leftFast)/fast b₀ = (d rightSlow-d leftSlow)/slow b₀ :=
    predicted_balance U ε
  rw [defect,show ∀ a b : ℝ, a/fast b₀ - b/slow b₀ =
      (a - (d rightFast-d leftFast))/fast b₀ - (b - (d rightSlow-d leftSlow))/slow b₀ by
    intro a b
    rw [sub_div a,sub_div b,e,sub_sub_sub_cancel_right]]
  refine (abs_sub _ _).trans_lt (add_lt_add ?_ ?_)
  · rw [abs_div,abs_of_pos (fast_pos critical_mem)]
    exact div_lt_div_of_pos_right (p.pair _ _ _ _) (fast_pos critical_mem)
  rw [abs_div,abs_of_pos (slow_pos critical_mem)]
  exact div_lt_div_of_pos_right (p.pair _ _ _ _) (slow_pos critical_mem)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.fast_shift
#print axioms MHDFourCusp.MHD.General.OnePeak.slow_shift
#print axioms MHDFourCusp.MHD.General.OnePeak.predicted_balance
#print axioms MHDFourCusp.MHD.General.OnePeak.NearTimes.pair
#print axioms MHDFourCusp.MHD.General.OnePeak.NearTimes.relation
