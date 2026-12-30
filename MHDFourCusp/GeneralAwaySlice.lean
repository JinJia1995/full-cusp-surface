import MHDFourCusp.GeneralAwayScale
import MHDFourCusp.GeneralSideDisk

/-!
# Horizontal bases and normalized variable-background restart disks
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

theorem Arrival.base_at (a : Arrival N q ε F p β φ ξ c G U u)
    (hs : 0 < s) {σ : ℝ} {x : Space}
    (time : ∀ w, |w-x 0| < σ/2 → s < G w-ε^50/2) :
    Collar.Base u u.sol s σ x := by
  intro z h hdist
  have ht : clock z = s := h
  have pos := hs.trans_eq ht.symm
  have near : |axis z-x 0| < σ/2 := by
    have le := (norm_le_pi_norm (Cartesian.spaceProj 2 z-x) 0).trans_lt hdist
    rw [Real.norm_eq_abs] at le
    exact le
  have live : z ∈ lowerDomain G ε := ⟨pos.le,ht.trans_lt (time _ near)⟩
  refine ⟨a.inside live,a.smooth z live pos,?_⟩
  filter_upwards [u.nhds_of_pos (a.inside live) pos,
    clock.continuous.continuousAt.eventually (lt_mem_nhds pos)] with w hw hp
  exact ((a.physical w hw).2 hp).2.1

theorem slice_of_disk {σ : ℝ} {m : ℕ} {f : Space → State} {x : Space} (hs : 0 < σ)
    (data : ∀ y, ‖y-x‖ ≤ 2*σ → ContDiffAt ℝ ∞ f y ∧
      dist (f y) (background β) < min (r/2) (1/16) ∧
      ∀ k, 1 ≤ k → k ≤ m+6 → σ^k * ‖iteratedFDeriv ℝ k f y‖ ≤ 1/8) :
    Collar.Slice (fun y => f (x+σ • y)) m β r := by
  intro z hz
  obtain ⟨sm,state,bound⟩ := data (x+σ • z) (by
    rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,mul_comm]
    exact mul_le_mul_of_nonneg_right hz hs.le)
  exact ⟨sm.comp z (f := fun y => x+σ • y)
    (contDiffAt_const.add (contDiffAt_const.smul contDiffAt_id)),state,
    fun k hk hm => (Fiber.CollarInverse.dilation f x z hs k).trans (bound k hk hm)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Arrival.base_at
#print axioms MHDFourCusp.MHD.General.Comparison.slice_of_disk
