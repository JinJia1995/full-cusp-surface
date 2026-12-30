import MHDFourCusp.GeneralAwayFar
import MHDFourCusp.GeneralAwayRestart

/-!
# Uniform patches outside the four centers up to twice the clock error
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

def ExteriorReady (β ρ L H ε : ℝ) : Prop :=
  (1+L)*ε < min (ρ/2/2) (1/16) ∧ 3^18*(1+H)*ε ≤ 1/8 ∧
  ∃ a > (0:ℝ), Restarts β (ρ/2) a ∧ ∃ k : ℕ,
    let σ := (k:ℝ)⁻¹
    0 < (k:ℝ) ∧ σ ≤ ε^40 ∧ 3*ε^50 < min (a*σ/2) (σ/16) ∧ 2*σ ≤ ε^7

theorem exterior_ready (hρ : 0 < ρ) (safe : Slab.Safe ρ) (L H : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ β ∈ fields, ExteriorReady β ρ L H ε := by
  obtain ⟨a,ha,cost⟩ := restart_disks (half_pos hρ) (safe.shrink (half_le_self hρ.le))
  have val : ∀ᶠ e in 𝓝 (0:ℝ), (1+L)*e < min (ρ/2/2) (1/16) :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const
      (by simpa using lt_min (half_pos (half_pos hρ)) (by norm_num : (0:ℝ)<1/16))
  have jets : ∀ᶠ e in 𝓝 (0:ℝ), 3^18*(1+H)*e < 1/8 :=
    (continuousAt_const.mul continuousAt_id).eventually_lt continuousAt_const (by norm_num)
  filter_upwards [val.filter_mono nhdsWithin_le_nhds,jets.filter_mono nhdsWithin_le_nhds,
    exterior_scale ha] with ε state high scale β hb
  obtain ⟨k,hk,_,hi,short,room⟩ := scale
  exact ⟨state,high.le,a,ha,cost β hb,k,hk,hi,short,room⟩

theorem exterior_patch (ok : ExteriorReady β ρ L H ε)
    (arr : ∀ j, Arrival N q ε F p β φ (η j) (ρ/2) G U (u j))
    (ref : General.Reference N n β φ ε B L d τ G T U) (hH : 0 ≤ H)
    (hN : 21 ≤ N) (hq : 1 ≤ q) (bounds : AwayBounds ε H x G U)
    (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S) (hρ : 0 < ρ)
    (floor : ε^50 < l) (time : ∀ y, l ≤ G y) {z : Point}
    (late : lowered G (ε^50/2) (axis z) ≤ clock z)
    (early : clock z < l+2*ε^50) (away : Far ε x (axis z)) :
    DiskPatch 5 u β (ρ/2) z := by
  obtain ⟨v,jet,a,_,solve,k,hk,hi,short,room⟩ := ok
  let σ := (k:ℝ)⁻¹
  let s := l-ε^50
  have he := ref.amplitude
  have hσ : 0 < σ := inv_pos.mpr hk
  have pow := pow_pos he.1 50
  have hs : 0 < s := sub_pos.mpr floor
  have top (w) : s < G w-ε^50/2 := by dsimp [s]; linarith only [time w,pow]
  have lo : s < clock z := by
    change G (axis z)-ε^50/2 ≤ clock z at late
    exact (top _).trans_le late
  have up : clock z < s+3*ε^50 := by dsimp [s]; linarith only [early]
  exact solve u (x := spaceProj 2 z) press
    ((Metric.ball_subset_ball (half_le_self hρ.le)).trans wide) (fun j => (arr j).greatest)
    hk (hi.trans (pow_le_one₀ he.1.le he.2.le)) hs short
    (Eventually.of_forall fun j => (arr j).far_disk ref hH hN hq bounds hs top
      (y := spaceProj 2 z) away hσ hi room v jet)
    z lo up (by rw [sub_self,norm_zero]; change 0 < 3*σ/8; positivity)

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.exterior_ready
#print axioms MHDFourCusp.MHD.General.Comparison.exterior_patch
