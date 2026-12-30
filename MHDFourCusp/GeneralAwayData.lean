import MHDFourCusp.TiltedCollarInterior
import MHDFourCusp.GeneralAwayReference
import MHDFourCusp.GeneralArrivalMixed
import MHDFourCusp.FirstWords

/-!
# Localized spatial bounds on the late horizontal slice of the actual solution
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Development Greatest)
open PressureWord.Top.Joint.Fiber (atLabel)
open PressureWord.Top.Joint.Collar (instant space_axis)
open PressureWord.Top.Joint
open CartesianEnergy.FiniteLimit (lowerDomain along)
open scoped ContDiff
variable {R G T : ℝ → ℝ} {β ε ρ r H B L s F c l : ℝ} {n N p P q k : ℕ}
  {τ x : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State} {S : Set State}
  {u : Development (Cauchy.problem S (cauchyDatum β φ ε ξ))}

def AwayBounds (ε H : ℝ) (x : Family → ℝ) (G : ℝ → ℝ) (U : PlaneRays.Profile) :=
  ∀ z, Buffered G ε z → (∀ i, ε^7 ≤ |z.2-x i|) →
    ∀ k ≤ 18, ‖iteratedFDeriv ℝ k U z‖ ≤ H*(ε^(36*k))⁻¹

theorem Arrival.away_data (a : Arrival N q ε F p β φ ξ c G U u)
    (ref : General.Reference N n β φ ε B L d τ G T U) (hH : 0 ≤ H)
    (hN : 21 ≤ N) (hq : 1 ≤ q) (bounds : AwayBounds ε H x G U)
    (hs : 0 < s) (time : ∀ w, s < G w-ε^50/2)
    {y : Space} (away : ∀ i, ε^7 ≤ |y 0-x i|) :
    ContDiffAt ℝ ∞ (Collar.slab u.sol s) y ∧ dist (Collar.slab u.sol s y) (background β) ≤ (1+L)*ε ∧
      ∀ k ≤ 18, ‖iteratedFDeriv ℝ k (Collar.slab u.sol s) y‖ ≤ (3^18*(1+H))*(ε^(36*k))⁻¹ := by
  have he := ref.amplitude
  let z := atLabel s y
  have tz : clock z = s := instant s y
  have ax : (planeProj z).2 = y 0 := space_axis s y
  have ht : 0 < clock z := hs.trans_eq tz.symm
  have hz : z ∈ lowerDomain G ε := ⟨ht.le,tz.trans_lt (time _)⟩
  have hy := below_closed (p := planeProj z) hz
  have seen := ref.present _ hy
  have sm := a.smooth _ hz ht
  have bound := a.comparison _ hz ht
  have near := (ref.state _ hy).small
  have words := bounds _ hy (fun i => by rw [ax]; exact away i)
  have eq := (Comparison.physical ref.regular seen).1
  have zero := bound 0 (by omega) (fun _ => 0)
  rw [spaceJet_zero,Pi.sub_apply] at zero
  have fee : ε^q/2 ≤ ε := (half_le_self (pow_nonneg he.1.le _)).trans
    (pow_le_of_le_one he.1.le he.2.le (by omega))
  refine ⟨sm.comp y (f := atLabel s) (contDiffAt_const.add (Cartesian.spatial 2).contDiff.contDiffAt),?_,?_⟩
  · rw [dist_eq_norm,add_mul,one_mul]
    exact (norm_sub_le_norm_sub_add_norm_sub (u.sol z) (planeLift U z) (background β)).trans
      (add_le_add (zero.trans fee) near)
  intro k hk
  have hp := pow_pos he.1 (36*k)
  have inv : 1 ≤ (ε^(36*k))⁻¹ := one_le_inv₀ hp |>.mpr (pow_le_one₀ he.1.le he.2.le)
  suffices ∀ α : Word k, ‖spaceJet α u.sol z‖ ≤ (1+H)*(ε^(36*k))⁻¹ by
    refine (ReferenceComparison.spatial_norm sm (by positivity) this).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hk) (by positivity)) (by positivity)
  intro α
  have hα := ((spaceJet_le_iterated α eq).trans (projected_norm k ref.regular seen)).trans
    (words k hk)
  have split : spaceJet α u.sol z =
      spaceJet α (u.sol-planeLift U) z + spaceJet α (planeLift U) z := by
    rw [spaceJet,spaceJet,spaceJet,JetEstimate.jet_sub sm eq,sub_add_cancel]
  rw [split,add_mul,one_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((bound k (by omega) α).trans (fee.trans (he.2.le.trans inv))) hα)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Arrival.away_data
