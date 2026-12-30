import MHDFourCusp.GeneralAwaySlice

/-!
# A horizontal disk for each regular approximant away from all four centers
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

def Far (ε : ℝ) (x : Family → ℝ) (y : ℝ) : Prop := ∀ i, 2*ε^7 ≤ |y-x i|

theorem Arrival.far_disk (arr : Arrival N q ε F p β φ ξ c G U u)
    (ref : General.Reference N n β φ ε B L d τ G T U) (hH : 0 ≤ H)
    (hN : 21 ≤ N) (hq : 1 ≤ q) (bounds : AwayBounds ε H x G U)
    (hs : 0 < s) (time : ∀ w, s < G w-ε^50/2)
    {y : Space} (away : Far ε x (y 0)) {σ : ℝ} (pos : 0 < σ)
    (hi : σ ≤ ε^40) (room : 2*σ ≤ ε^7)
    (value : (1+L)*ε < min (r/2) (1/16)) (jet : 3^18*(1+H)*ε ≤ 1/8) :
    Collar.Base u u.sol s σ y ∧
      Collar.Slice (fun z => Collar.slab u.sol s (y+σ • z)) 6 β r := by
  refine ⟨arr.base_at hs (fun w _ => time w),slice_of_disk pos ?_⟩
  intro z hz
  have gap (i : Family) : ε^7 ≤ |z 0-x i| := by
    have shift : |y 0-z 0| ≤ ε^7 := by
      rw [abs_sub_comm,← Real.norm_eq_abs]
      exact (norm_le_pi_norm (z-y) 0).trans (hz.trans room)
    linarith only [away i,shift,abs_sub_le (y 0) (z 0) (x i)]
  obtain ⟨sm,near,high⟩ := arr.away_data ref hH hN hq bounds hs time gap
  refine ⟨sm,near.trans_lt value,?_⟩
  intro k hk hm
  exact (disk_cost (Ioo_subset_Ioc_self ref.amplitude) pos hi (by positivity)
    hk (high k (by omega))).trans jet

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Arrival.far_disk
