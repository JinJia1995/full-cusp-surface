import MHDFourCusp.GeneralEntrancePoint

/-!
# Actual pressure errors and the longitudinal derivative on the three-dimensional solution
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneEquations (Point pulled amplitude)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {c : PlaneBounds} {b ε ρ l B w t a x u y v : ℝ} {φ : ℝ → State}
    {R : ℝ → ℝ} {U : Profile} {d : Localization.Profile} {i : Family}
    {N : ℕ} {z : State} {vel : Family → ℝ}

variable {r J : ℝ}

variable {m : ℝ} {q : Point}

open Cusp FullBoundary FullAtlas Regional
open CartesianEnergy (clock)
open PressureRows (db)
open Divergence (Field)
open Comparison (NearFaces Cylinder)
open MHDFourCusp.Terminal (LevelMap)
variable {V : Field} {k n : ℕ} {θ : FullCover.Angles}

open PressureRows (pressureX jetAt)


def levelError (J ε : ℝ) (n : ℕ) := J*‖coord p‖/ε * ε^n

def gradient (i : Family) (b ε : ℝ) (V : Field) (x : Divergence.Point) :=
  pressureX (Pressure.row (ε*gauge i b)) (jetAt V x)

variable (h : Inlet c i b ε w r B J t a x d R U z N)
include h

theorem Inlet.row_price {Z : State} (hZ : ‖Z‖ ≤ ε^n) :
    |Pressure.row (ε*gauge i b) Z| ≤ levelError J ε n := by
  have he := h.band.amplitude
  rw [← Real.norm_eq_abs]
  apply ((Pressure.row _).le_opNorm _).trans
  have hJ := zero_lt_one.trans h.cost.one
  refine mul_le_mul ?_ hZ (norm_nonneg _) (by positivity)
  apply (norm_smul ((ε*gauge i b)⁻¹) (coord p)).trans_le
  rw [Real.norm_eq_abs,mul_inv,abs_mul,abs_of_pos (inv_pos.mpr he),
    div_eq_inv_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.cost.cost (norm_nonneg _))
    (inv_pos.mpr he).le

theorem Inlet.level_derivative (hq : (u,m) ∈ opening J r t) (θ : FullCover.Angles)
    (hd : DifferentiableAt ℝ V (surfacePoint i b ε a r d U z θ (u,m))) :
    HasDerivAt (physicalLevel i b ε a r d U z V θ u)
      (planeGap i b ε a r d U z (u,m) * gradient i b ε V (surfacePoint i b ε a r d U z θ (u,m))) m := by
  have hv := hd.hasFDerivAt.comp_hasDerivAt m (h.surface_derivative hq θ)
  have H := (Pressure.row (ε*gauge i b)).hasFDerivAt.comp_hasDerivAt m (hv.sub_const z)
  rw [map_smul,map_smul,smul_eq_mul] at H
  exact H

theorem Inlet.base_gradient (hq : (u,m) ∈ opening J r t) (θ : FullCover.Angles) :
    planeGap i b ε a r d U z (u,m) *
      gradient i b ε (planeLift U) (surfacePoint i b ε a r d U z θ (u,m)) = 1 := by
  have base := h.level_derivative hq θ ((h.base_smooth hq θ).differentiableAt (by simp))
  apply HasDerivAt.unique base
  apply (hasDerivAt_id m).congr_of_eventuallyEq
  filter_upwards [continuousAt_id.abs.eventually_lt continuousAt_const hq.2] with w hw
  exact h.base_level (m := w) ⟨hq.1,hw⟩ θ

theorem Inlet.read_level (hk : 1 ≤ k) (work : Plateau k n ε c.W t x U V)
    (hu : u ∈ outerTimes t ε r) (hm : |m| < pressureWidth J r) (θ : FullCover.Angles) :
    let X := surfacePoint i b ε a r d U z θ (u,m)
    let G := planeGap i b ε a r d U z (u,m)
    |physicalLevel i b ε a r d U z V θ u m-m| ≤ levelError J ε n ∧
    HasDerivAt (physicalLevel i b ε a r d U z V θ u) (G*gradient i b ε V X) m ∧
    |G*gradient i b ε V X-1| ≤ G*levelError J ε n := by
  intro X G
  have hq := inside_time h.band.amplitude hu hm
  obtain ⟨sm,jet⟩ := work _ (h.point_mem hu hm θ)
  have dv : DifferentiableAt ℝ V X := sm.differentiableAt (by exact_mod_cast hk)
  have dp : DifferentiableAt ℝ (planeLift U) X := (h.base_smooth hq θ).differentiableAt (by simp)
  refine ⟨?_,h.level_derivative hq θ dv,?_⟩
  · have hz : ‖V X-planeLift U X‖ ≤ ε^n := jet [] (by simp)
    have eq := h.base_level hq θ
    apply le_of_eq_of_le (congrArg (fun j => |physicalLevel i b ε a r d U z V θ u m-j|) eq.symm)
    dsimp only [physicalLevel]
    rw [← map_sub,sub_sub_sub_cancel_right]
    exact h.row_price hz
  · have hd : ‖fderiv ℝ (fun y => V y-planeLift U y) X db‖ ≤ ε^n := jet [some 0] hk
    rw [fderiv_sub dv dp,ContinuousLinearMap.sub_apply] at hd
    have price := h.row_price hd
    have eq : G * gradient i b ε (planeLift U) X = 1 := h.base_gradient hq θ
    rw [← eq,← mul_sub,abs_mul,abs_of_pos (show 0 < G from h.spacing_pos hq)]
    rw [map_sub] at price
    exact mul_le_mul_of_nonneg_left price (h.spacing_pos hq).le

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Inlet.row_price
#print axioms MHDFourCusp.MHD.General.Inlet.level_derivative
#print axioms MHDFourCusp.MHD.General.Inlet.base_gradient
#print axioms MHDFourCusp.MHD.General.Inlet.read_level
