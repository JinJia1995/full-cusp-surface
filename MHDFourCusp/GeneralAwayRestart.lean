import MHDFourCusp.GeneralAwaySlice
import MHDFourCusp.GeneralAwayDomain

/-!
# Uniform restart and recovery of the actual solution on interior disks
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
open Cartesian (time spaceProj)
variable {η : ℕ → Space → State}
  {u : ∀ j, Development (Cauchy.problem S (cauchyDatum β φ ε (η j)))}

def Restarts (β r a : ℝ) : Prop :=
  ∀ {S : Set State} {g : ℕ → Cauchy.Datum} (u : ∀ j, Development (Cauchy.problem S (g j)))
    {L : ℕ} {s h : ℝ} {x : Space},
    let σ := (L:ℝ)⁻¹
    S ⊆ Ω → Metric.ball (background β) r ⊆ S → (∀ j, Greatest (u j)) →
    0 < (L:ℝ) → σ ≤ 1 → 0 < s → h < min (a*σ/2) (σ/16) →
    (∀ᶠ j in along, Collar.Base (u j) (u j).sol s σ x ∧
      Collar.Slice (fun y => Collar.slab (u j).sol s (x+σ • y)) 6 β r) →
    ∀ z, s < clock z → clock z < s+h → ‖spaceProj 2 z-x‖ < 3*σ/8 →
      DiskPatch 5 u β r z

theorem restart_disks (hr : 0 < r) (safe : Slab.Safe r) :
    ∃ a > (0:ℝ), ∀ β ∈ fields, Restarts β r a := by
  obtain ⟨a,ha,A,hA,solve⟩ := Collar.patch_near (show 1 ≤ 6 by decide) hr
  refine ⟨a,ha,?_⟩
  intro β hb S g u L s h x σ press wide greatest hL small hs short data z lo hi near
  have pos : 0 < σ := inv_pos.mpr hL
  have nb : ∀ᶠ p in 𝓝 z, clock p ∈ Ioo s (s+h) ∧ ‖spaceProj 2 p-x‖ < 3*σ/8 :=
    (clock.continuous.continuousAt.eventually (Ioo_mem_nhds lo hi)).and
      (((spaceProj 2).continuous.continuousAt.sub continuousAt_const).norm.eventually
        (gt_mem_nhds near))
  obtain ⟨δ,hδ,stay⟩ := Metric.eventually_nhds_iff.mp nb
  have fee : σ^8/2 ≤ σ := (half_le_self (pow_pos pos _).le).trans
    (pow_le_of_le_one pos.le small (by decide))
  refine ⟨δ,hδ,A/σ^(8*6),by positivity,?_⟩
  filter_upwards [data] with j hj p hp
  obtain ⟨v,patch,range⟩ := solve β hb L s x _ σ pos hL fee hj.2
  obtain ⟨inside,values⟩ := patch.attach_in (greatest j) press rfl rfl (fun _ => rfl)
    (fun _ _ => rfl) range (fun p ht hx => wide (range p ht hx))
    ((safe.cone hb).1.speed (g j)) hs pos (mul_pos ha pos) hj.1 short
  obtain ⟨⟨t₀,t₁⟩,dist⟩ := stay hp
  have dt : clock p - s ≤ h := by linarith only [t₁]
  obtain ⟨mem,sm,_,jet⟩ := inside p t₀.le dt dist.le
  refine ⟨mem,sm,Metric.ball_subset_closedBall (values p t₀.le dt dist.le),?_⟩
  intro α hα
  exact (jet α hα).trans (div_le_div_of_nonneg_left hA (pow_pos pos _)
    (pow_le_pow_of_le_one pos.le small (Nat.mul_le_mul_left _ hα)))

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.restart_disks
