import MHDFourCusp.PeakPredict

/-!
# Uniform gaps need only be assumed for consecutive surfaces
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Comparison (CompleteSlice ChartBall RoofResult IncomingSurface regularSlice Expansion)
open FullBoundary (Development)
open FullAtlas (event)
open CartesianEnergy.Sobolev (H representative embed surface)
open MHDFourCusp.Cauchy (SurfaceData TorusPeriodic)
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1200

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

variable {T : SurfaceData} {y : Family → FullCover.Angles} {U : ℝ → ℝ}
    {ε η δ h : ℝ} {r : Rank}

def Successive (r : Rank) (h : ℝ) (T : SurfaceData) (y : Family → FullCover.Angles) :=
  ∀ i j, (r i).val + 1 = (r j).val → h ≤ T j (y j) - T i (y i)

theorem Ranked.successive (a : Ranked r h T) (y : Family → FullCover.Angles) :
    Successive r h T y := by
  intro i j e
  exact ((a i j (by omega)).gap _ _).le

theorem Successive.gap (a : Successive r h T y) (pos : 0 < h)
    {i j : Family} (lt : r i < r j) : h ≤ T j (y j) - T i (y i) := by
  let u (z : Fin 4) := T (r.symm z) (y (r.symm z)) - (z.val : ℝ)*h
  have m : Monotone u := by
    apply Fin.monotone_iff_le_succ.mpr
    intro z
    have g := a (r.symm z.castSucc) (r.symm z.succ) (by simp)
    simp only [u,Fin.val_succ,Fin.coe_castSucc,Nat.cast_add,Nat.cast_one]
    linarith only [g]
  have g := m lt.le
  simp only [u,Equiv.symm_apply_apply] at g
  have k := mul_le_mul_of_nonneg_right (step lt) pos.le
  unfold slots at k
  linarith only [k,g]

theorem NearTimes.listed (p : NearTimes U ε η δ T) (a : Successive r h T y)
    (pos : 0 < h) (lt : 2*δ < h) : Ten r := by
  apply (predicted_balance U ε).classify
  intro i j b
  linarith only [lt,a.gap pos b,(abs_lt.mp (p.pair i j (y i) (y j))).2]

theorem NearTimes.opposites (p : NearTimes U ε η δ T) (low : Small 2 (η*ε) U)
    {i j : Family} (eq : shift₀ i = shift₀ j) (z w : FullCover.Angles) :
    |T j w - T i z| < 4*δ := by
  have a := abs_lt.mp (p.pair i j z w)
  rw [prediction,prediction,eq] at a
  apply abs_lt.mpr
  constructor <;> linarith only [a,abs_lt.mp (p.2 low i),abs_lt.mp (p.2 low j)]

theorem Successive.excludes (a : Successive r h T y) (pos : 0 < h)
    (g : |T rightFast (y rightFast) - T leftFast (y leftFast)| < h) : False := by
  rcases lt_or_gt_of_ne (r.injective.ne (by decide : leftFast ≠ rightFast)) with lt|lt
  · exact (not_lt_of_ge (a.gap pos lt)) (abs_lt.mp g).2
  linarith only [a.gap pos lt,(abs_lt.mp g).1]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Ranked.successive
#print axioms MHDFourCusp.MHD.General.OnePeak.Successive.gap
#print axioms MHDFourCusp.MHD.General.OnePeak.NearTimes.listed
#print axioms MHDFourCusp.MHD.General.OnePeak.NearTimes.opposites
#print axioms MHDFourCusp.MHD.General.OnePeak.Successive.excludes
