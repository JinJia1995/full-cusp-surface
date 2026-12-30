import MHDFourCusp.GeneralCoreEarlier

/-!
# An extension past the least time at positive distance from a limiting contact
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open FullBoundary (Problem Development Greatest)
open PressureWord.Top.Joint
open PressureWord.Top.Joint.Fiber (Budget PencilBounds MeasuredPencil coreWidth coreWidth_pos)
open CartesianEnergy.FiniteLimit (along)
open Cartesian (time spaceProj)
open FullCover (Angles)
open FullAtlas (event event_coordinates)
open PressureRows (Eigen label)
open Cauchy.FirstLimit (gap reach reach_pos ledge)
open scoped ContDiff
variable {β ε ρ X τ₀ t₀ r t W₁ D₀ : ℝ} {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {G : ℝ → ℝ} {i : Family} {e : Eigen} {b : PencilBounds} {m : ℕ}
  {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {A Y : ℕ → Angles → ℝ} {T Z : Angles → ℝ}

theorem IncomingDisks.later (all : IncomingDisks u β ρ t₀ X t r T Z)
    (hr : 0 < r) (start : 0 < t₀) (ht : t₀ < t) (hρ : 0 < ρ)
    (press : S ⊆ Ω) (wide : Metric.ball (background β) ρ ⊆ S)
    (great : ∀ j, Greatest (u j)) (good : ∀ j, Slab.Physical (u j))
    {a : ℝ} (ha : 0 < a) (restart : Restarts β (ρ/2) a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h > (0:ℝ), ∀ p : Point, |axis p-X| < r/4 → t ≤ clock p →
      δ ≤ gap T Z t (axis p) (FullAtlas.transverse p) → clock p < t+h →
      DiskPatch 5 u β (ρ/2) p := by
  obtain ⟨H,hH,old⟩ := all δ hδ
  let d := min (reach r δ) (t-t₀)
  have hd : 0 < d := lt_min (reach_pos hr hδ) (sub_pos.mpr ht)
  have d₁ : d ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨L,hL,room,fee⟩ := ReferenceComparison.small_disk_order 12 hH
    (by norm_num : (0:ℝ)<1/8) zero_lt_one hd
  let σ := (L:ℝ)⁻¹
  have hσ : 0 < σ := inv_pos.mpr hL
  change 2*σ < d at room
  have small : σ ≤ 1 := by linarith only [room,hσ,d₁]
  let h := min (a*σ/2) (σ/16)/4
  have hh : 0 < h := by unfold h; positivity
  have span : 2*h < min (a*σ/2) (σ/16) := by unfold h at *; linarith only [hh]
  have low : t₀ < t-h := by
    linarith only [room,(lt_min_iff.mp span).2,hσ,show d ≤ t-t₀ from min_le_right _ _]
  have hs := start.trans low
  refine ⟨h,hh,?_⟩
  intro p core late away up
  have disk := old t le_rfl h hh p core away
  refine restart u (x := spaceProj 2 p) press
    ((Metric.ball_subset_ball (half_le_self hρ.le)).trans wide) great hL small hs span ?_ p
    ((sub_lt_self _ hh).trans_le late) (by linarith only [up]) ?_
  · filter_upwards [disk] with j bound
    apply slice_ready hσ hs (good j) (by simpa only [mul_one] using fee)
    intro z stamp near
    exact bound z (low.trans_eq stamp.symm) stamp.le (near.trans
      (room.le.trans (min_le_left _ _)))
  · rw [sub_self,norm_zero]
    change 0 < 3*σ/8
    positivity

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingDisks.later
