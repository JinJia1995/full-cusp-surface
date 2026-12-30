import MHDFourCusp.GeneralEntranceAssemble
import MHDFourCusp.GeneralEntranceRebase
import MHDFourCusp.TiltedChartEntryRate

/-!
# Incoming order, physical rate and lifespan for a chart in two amplitude units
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

open General.Entry.Sample (AccurateFace ScaleRoom)
open FullBoundary (Development Problem)
open Fiber (Trial Budget atLabel entry_rate_eq)
variable {ε τ K₀ : ℝ} {i : Family} {P : Problem 2 State}
    {u : Development P} {w : Budget} {α : Cell b → ℝ} {G₀ : Cell b → ℝ}

def charge (i : Family) (K₀ G : ℝ) := (1+2*G)*K₀ + (2*G)*i.k + 1

theorem true_rate (he : ε ∈ Ioc 0 1) (hη : η ∈ Icc ε (2*ε))
    {v y : ℝ} (hy : |y| ≤ G) (h : |v+ε*i.k| ≤ K₀*ε^2) :
    |(1+η*y)*v + ε*i.k| ≤ charge i K₀ G*ε^2 := by
  have hy' : |(η/ε)*y| ≤ 2*G := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (he.1.le.trans hη.1) he.1.le)]
    exact mul_le_mul ((div_le_iff₀ he.1).mpr hη.2) hy (abs_nonneg _) (by norm_num)
  have price := tilted_entry_rate he.1 he.2 hy' h
  rw [← mul_assoc ε (η/ε),mul_div_cancel₀ _ he.1.ne'] at price
  exact price.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _))

theorem accurate_window (he : 0 < ε) {C : ℝ} (small : C*ε ≤ i.k/50)
    (h : AccurateFace i B q ε C) :
    (∀ z ∈ Icc B.lo B.hi, (49/50)*i.k*ε^51 ≤ q.J (event B.start z)) ∧
    ∀ z ∈ Icc B.lo B.hi, z 0 = 0 → q.J (event B.start z) ≤ (51/50)*i.k*ε^51 := by
  have err := mul_le_mul_of_nonneg_right small (pow_pos he 51).le
  rw [mul_assoc C ε,← pow_succ'] at err
  exact ⟨fun z hz => (by linarith only [err] : _ ≤ i.k*ε^51-C*ε^52).trans (h.lower z hz),
    fun z hz h₀ => (h.axis z hz h₀).trans (by linarith only [err])⟩

theorem enough_time (he : 0 < ε) (hs : η ∈ Icc ε (τ*ε))
    (room : ScaleRoom i G τ) (ht : 0 < T) {m : ℝ → ℝ} {J : ℝ → Cell b → ℝ}
    (last : LastSpacing i η 0 T J m G₀)
    (low : ∀ y, (49/50)*i.k*ε^51 ≤ J 0 y) :
    η^50/16 ≤ T := by
  obtain ⟨z,_,hz⟩ := last.contact
  have h := (low z).trans (hz 0 ⟨le_rfl,ht⟩).2.2
  rw [sub_zero] at h
  have ep := he.trans_le hs.1
  apply le_of_mul_le_mul_left _ (mul_pos (fastFactor_pos i) ep)
  have cap := mul_le_mul_of_nonneg_left (room.power_le he hs (le_refl 51)) i.k_pos.le
  unfold fastFactor at *
  linarith only [cap,h,mul_pos i.k_pos (pow_pos he 51)]

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.true_rate
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.accurate_window
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.enough_time
