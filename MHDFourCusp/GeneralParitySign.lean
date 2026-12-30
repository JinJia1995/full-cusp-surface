import MHDFourCusp.GeneralParityPole

/-!
# Opposite pressure singularities force opposite signs of the magnetosonic speeds
-/
set_option autoImplicit false
set_option maxHeartbeats 690000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Parity
open Cusp Set Filter Topology
open FullBoundary (Development Greatest)
open FullAtlas (event)
open FullCover (Angles)
open Divergence (Point Field dt dx spatial)
open scoped ContDiff
set_option synthInstance.maxHeartbeats 170000
set_option synthInstance.maxSize 1100
open Cartesian (time e)
open FullAtlas (time_event)
open MHDFourCusp.Cauchy (under shift Regular Admissible Neighborhood)
variable {b r t : ℝ} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem (Metric.ball (background b) r) g)}
open PressureRows (D db)
open CartesianEnergy.FiniteLimit (exclusion_of_pole)
variable {y : Angles} {X s ε : ℝ} {i j : Family}

theorem signed_gauge (i : Family) (hb : b ∈ fields) (he : 0 < ε) :
    i.sign * (ε*gauge i b)⁻¹ < 0 := by
  have pos := lt_of_le_of_lt (Real.sqrt_nonneg _) (genuine_direction i (background_oblique hb))
  rw [mul_inv_rev,gauge,inv_div,← mul_assoc,← mul_div_assoc]
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg pos (neg_lt_zero.mpr i.k_pos)) (inv_pos.mpr he)

theorem signs (hb : b ∈ fields) (he : 0 < ε) {Z : State}
    (hi : 0 < (-Pressure.row (ε*gauge i b)) Z) (hj : 0 < Pressure.row (ε*gauge j b) Z) :
    j.sign = -i.sign := by
  change 0 < -((ε*gauge i b)⁻¹ * Z p) at hi
  change 0 < (ε*gauge j b)⁻¹ * Z p at hj
  have ne : j.sign ≠ i.sign := by
    intro e
    have pos := mul_pos_of_neg_of_neg (signed_gauge i hb he) (signed_gauge j hb he)
    rw [e,mul_mul_mul_comm,← sq,i.sign_sq,one_mul] at pos
    have neg := mul_neg_of_neg_of_pos (neg_pos.mp hi) hj
    rw [mul_mul_mul_comm] at neg
    exact (not_lt_of_ge (mul_nonneg pos.le (mul_self_nonneg _))) neg
  rcases i.sign_cases with a|a <;> rcases j.sign_cases with c|c <;> norm_num [a,c] at ne ⊢

theorem opposite_sign (hb : b ∈ fields) (he : 0 < ε)
    (hi : Tendsto (fun s => (-Pressure.row (ε*gauge i b)) (D db u.sol (event s X y)))
      (𝓝[<] t) atTop)
    (hj : Tendsto (fun s => Pressure.row (ε*gauge j b) (D db u.sol (event s X y)))
      (𝓝[<] t) atTop) : j.sign = -i.sign := by
  obtain ⟨s,hs,hs'⟩ := ((hi.eventually (eventually_gt_atTop 0)).and
    (hj.eventually (eventually_gt_atTop 0))).exists
  exact signs hb he hs hs'

end MHDFourCusp.MHD.General.Parity
end
#print axioms MHDFourCusp.MHD.General.Parity.signed_gauge
#print axioms MHDFourCusp.MHD.General.Parity.signs
#print axioms MHDFourCusp.MHD.General.Parity.opposite_sign
