import MHDFourCusp.GeneralWallBridge
import MHDFourCusp.GeneralSidePrepare

/-!
# Rescaled pressure and spectral margins at the incoming background
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
open Cusp Set Filter Topology
open FullCover (Angles Slope)
open PressureRows (Chart Eigen Axis)
open PressureEnergy (Box event Space)
open Divergence (dt)
open Fiber (uniformClockCost torusProfile torusProfile_smooth entranceClock_smooth entranceClock_zero
  torus_clock_jet_uniform torus_clock_jet_uniform_of_pos)
open General.Entry.Sample (Static FaceJets)
open MHDFourCusp.Terminal.EntranceCell (MatchesFace)
open LowerMatrix (normalized normalized_smooth)
open Cut (canonicalCut entryBox)
open scoped ContDiff

variable {B b : Box} {q f : Chart} {e : Eigen} {K : Set Q}
    {η D r A M H E Y ρ T L V B₀ G L₁ H₁ c Λ ν₀ Δ d : ℝ} {N j : ℕ}
    {cut : ℝ → ℝ} {v : Slope}

open FullBoundary (Development Greatest)
open PressureRows (db dy)
open MHDFourCusp.Terminal.EntranceCell.Compression.Tilted (Lapse atlas position)
open General.Entry.Sample (Site spectralSet ScaleRoom)
open Cut (HighField)
open Fiber (HighPencil Trial fieldBudget)
variable {R ε δ : ℝ} {i : Family} {S : Set State} {g : Cauchy.Datum}
    {u : Development (Cauchy.problem S g)} {c₀ : General.PlaneBounds} {B₁ J₁ : ℝ}
    {s : Site c₀ i B₁ J₁ R} {m : ℕ}
open General (background fields)
open General.Entry.Sample (scaled_twice across_units)
open GraphVector.Centered (Branch Room)
open GraphVector.FixedWall (restart_threshold_at)
variable {β C κ : ℝ}

theorem Aligned.branch (h : Aligned s u B q β δ ε η A D j) (hη : 0 < η)
    (hκ : κ ≤ s.r/4) : Branch (background β) q.e κ := by
  intro x hx
  have center : dist (background β,(0 : PressureRows.Slopes)) (s.u,0) ≤ s.r/4 := by
    rw [Prod.dist_eq,dist_self]
    exact max_le h.center ((dist_nonneg).trans h.center)
  have safe : dist x (s.u,0) ≤ s.r := by
    apply (dist_triangle _ (background β,0) _).trans
    linarith only [Metric.mem_closedBall.mp hx,center,hκ,s.lens.pos]
  rw [h.front.row,scaled_twice]
  have reg := s.lens.signed_spectrum (mul_ne_zero hη.ne' s.scale) (Metric.mem_closedBall.mpr safe)
  exact ⟨reg.regular,reg.speed,reg.vector⟩

theorem Aligned.row (h : Aligned s u B q β δ ε η A D j) (hη : 0 < η) :
    ‖q.e.ℓ‖ ≤ ‖(s.e.scaled s.d).ℓ‖ / η := by
  rw [h.front.row]
  change ‖η⁻¹ • (s.e.scaled s.d).ℓ‖ ≤ _
  refine (norm_smul_le η⁻¹ (s.e.scaled s.d).ℓ).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hη),div_eq_mul_inv,mul_comm]

theorem Aligned.start (h : Aligned s u B q β δ ε η A D j) (hη : η ∈ Ioc 0 1)
    (hD : 0 ≤ D) (y : Space) (hy : y ∈ Icc B.lo B.hi) :
    dist (q.args (event B.start y)) (background β,0) ≤ (D+1)*η := by
  rw [Chart.args,Prod.dist_eq,dist_zero_right,add_mul,one_mul]
  apply max_le
  · exact (h.close y hy).trans (le_add_of_nonneg_right hη.1.le)
  · exact (h.tilt y hy).trans ((pow_le_of_le_one hη.1.le hη.2 (by decide : 53 ≠ 0)).trans
      (le_add_of_nonneg_left (mul_nonneg hD hη.1.le)))

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Aligned.branch
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Aligned.row
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Aligned.start
