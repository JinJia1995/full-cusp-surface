import MHDFourCusp.GeneralSideMargin
import MHDFourCusp.GeneralSideWalls

/-!
# The two endpoint prices on the original subcell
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

theorem Run.letter (w : Run u B q η Δ R N) (reg : w.Regular Y) (hN : 1 ≤ N) :
    ∀ t ∈ Ico 0 w.T, ∀ z : Cell w.cell,
      z.val 0 = w.cell.lo 0 ∨ z.val 0 = w.cell.hi 0 →
      ‖jet [none] (w.chart.Φ ∘ w.clock) (event t z)‖ ≤ Y := by
  intro t ht z hz
  let b' := entryBox w.width ht.1
  have low : b'.weight z.val < 1 := by
    have wall : z.val 0 = b'.lo 0 ∨ z.val 0 = b'.hi 0 := hz
    rcases wall with left|right
    · rw [Box.weight,left,b'.left]
      norm_num
    · rw [Box.weight,right,b'.right]
      norm_num
  exact ((reg t ht).2 t (right_mem_Icc.mpr ht.1) z z.property
    (Or.inl low) [none] (by decide) hN).2

theorem Run.wall_bound (w : Run u B q η Δ R N)
    (h : Aligned s u B q β δ ε η A D j) (hη : η ∈ Ioc 0 1) :
    let l := q.Φ (event B.start w.cell.lo)
    let r := q.Φ (event B.start w.cell.hi)
    ∀ z : Cell w.cell, ∀ a, (z.val 0 = w.cell.lo 0 ∧ a = l) ∨ (z.val 0 = w.cell.hi 0 ∧ a = r) →
      |q.Φ (event B.start z)-a| ≤ 1*η^26 ∧ Δ*η^2/4 ≤ |z.val 0| := by
  intro l r z a ha
  have pw : η^52 ≤ 1*η^26 := by
    rw [one_mul]
    exact pow_le_pow_of_le_one hη.1.le hη.2 (by decide)
  have cost (v : Cell w.cell) (hv : z.val 0 = v.val 0) :=
    (h.change ⟨z,w.sub z.property⟩ ⟨v,w.sub v.property⟩ hv).trans pw
  rcases ha with ⟨hl,rfl⟩|⟨hr,rfl⟩
  · refine ⟨cost ⟨_,left_mem_Icc.mpr w.cell.sides⟩ hl,?_⟩
    rw [hl]
    change Δ*η^2/4 ≤ |-(Δ*η^2)|
    rw [abs_neg,abs_of_pos w.width]
    linarith only [w.width]
  · refine ⟨cost ⟨_,right_mem_Icc.mpr w.cell.sides⟩ hr,?_⟩
    rw [hr]
    change Δ*η^2/4 ≤ |Δ*η^2|
    rw [abs_of_pos w.width]
    linarith only [w.width]

end MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.letter
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.EntryEnergy.Run.wall_bound
