import MHDFourCusp.GeneralSlabUnit
import MHDFourCusp.TiltedCollarDisk

/-!
# Rescaled data localized about a variable magnetic field
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open Fiber (atLabel entranceClock torusProfile torusProfile_smooth entranceClock_smooth
  entranceClock_zero torusProfile_bound uniformClockCost)
open PressureRows (Chart Eigen Args Axis D db dy)
open PressureEnergy (Space Box event)
open FullBoundary (Problem Development Greatest)
open FullCover (Angles Slope)
open Cartesian (time spaceProj)
open scoped ContDiff
variable {q f : Chart} {e : Eigen} {U : State} {x : Point} {y : Space} {N m : ℕ}
    {K : Set Args} {A B C Y R s t₀ κ ε : ℝ}

open General (background fields)
open General.Slab (reference_offset reference_zone unit_word)
open Divergence (Field SolvesAt dt)
open Fiber.CollarInverse (FootData imagePoint footPrice normalized_footprint footprint_margin
  scaled_positive)
variable {b r ρ Δ c σ : ℝ} {L : ℕ} {g : Space → State} {z₀ : Space}

/-- Only regularity on the normalized disk is needed. The order-zero
estimate follows the actual magnetic background. -/
def Slice (g : Space → State) (m : ℕ) (b r : ℝ) : Prop :=
  ∀ z, ‖z‖ ≤ 2 → ContDiffAt ℝ ∞ g z ∧
    dist (g z) (background b) < min (r/2) (1/16) ∧
    ∀ n, 1 ≤ n → n ≤ m+6 → ‖iteratedFDeriv ℝ n g z‖ ≤ 1/8

theorem Slice.ready (hb : b ∈ fields)
    (hg : Slice (fun y => g (z₀+(L:ℝ)⁻¹ • y)) m b r) :
    Ready (m+6) 1 (1/8) L z₀ g := by
  intro z hz f
  let w := fun y => g (z₀+(L:ℝ)⁻¹ • y)
  have diff : ContDiffAt ℝ ∞ w z := (hg z hz).1
  change ContDiffAt ℝ ∞ (fun y => (1/8 : ℝ)⁻¹ • (w y-MHD.rest)) z ∧
    ∀ n ≤ m+6, ‖iteratedFDeriv ℝ n (fun y => (1/8 : ℝ)⁻¹ • (w y-MHD.rest)) z‖ ≤ 1
  have val := (hg z hz).2
  refine ⟨contDiffAt_const.smul (diff.sub contDiffAt_const),?_⟩
  intro n hn
  have le : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have d := diff.of_le le
  rw [iteratedFDeriv_const_smul_apply' (d.sub contDiffAt_const)]
  refine (norm_smul_le (1/8:ℝ)⁻¹ (iteratedFDeriv ℝ n (fun y => w y - MHD.rest) z)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < (1/8:ℝ)⁻¹),
    inv_mul_le_iff₀ (by norm_num : (0:ℝ) < 1/8),mul_one]
  by_cases h : n = 0
  · subst n
    rw [norm_iteratedFDeriv_zero,← dist_eq_norm]
    have small := (lt_min_iff.mp val.1).2
    exact (dist_triangle _ (background b) _).trans
      ((add_le_add small.le (reference_offset hb)).trans_eq (by norm_num))
  simp only [sub_eq_add_neg]
  rw [iteratedFDeriv_add_apply' d contDiffAt_const,iteratedFDeriv_const_of_ne h,
    Pi.zero_apply,add_zero]
  exact val.2 n (by omega) hn

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.Slice.ready
