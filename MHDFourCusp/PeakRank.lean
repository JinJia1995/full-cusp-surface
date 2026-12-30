import MHDFourCusp.PeakOffsets
import MHDFourCusp.OrderRanks

/-!
# Fixed velocities with the same pressure realize all strict orders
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

def slots (r : Rank) (i : Family) : ℝ := (r i).val
def Ranked (r : Rank) (h : ℝ) (T : SurfaceData) :=
  ∀ i j, r i < r j → Before T i j h

theorem step {r : Rank} {i j : Family} (lt : r i < r j) :
    1 ≤ slots r j - slots r i := by
  rw [le_sub_iff_add_le]
  unfold slots
  exact_mod_cast (by omega : 1 + (r i).val ≤ (r j).val)

variable {r : Rank} {v u : ℝ → ℝ} {D t ε K : ℝ} {T : SurfaceData}

theorem fixed_size (ht : 0 < t) (h : 4*K*t < 1) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e, ∀ i j,
      2*K*(ε^2+ε*t+t^3)+ε*(shift₀ i-shift₀ j) < t^2/2 := by
  have all : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i j, 2*K*(ε^2+ε*t+t^3)+ε*(shift₀ i-shift₀ j) < t^2/2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have c : Continuous (fun x => 2*K*(x^2+x*t+t^3)+x*(shift₀ i-shift₀ j)) := by fun_prop
    exact c.continuousAt.eventually_lt continuousAt_const
      (by linarith only [mul_lt_mul_of_pos_right h (sq_pos_of_pos ht)])
  obtain ⟨e,he,_,run⟩ := right_interval all
  exact ⟨e,he,fun ε hε => run ε (Ioo_subset_Icc_self hε)⟩

theorem fixed_order (he : 0 < ε)
    (goal : ∀ i, offset v u i = D+slots r i)
    (small : ∀ i j, 2*K*(ε^2+ε*t+t^3)+ε*(shift₀ i-shift₀ j) < t^2/2)
    (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i))
    (h : TimeEstimate v u t ε K T) : Ranked r (t^2/2/ε) T := by
  intro i j lt
  apply before hp hc
  intro y z
  have bound (a : Family) (w : FullCover.Angles) :
      |ε*T a w - (τ₀+(D+slots r a)*t^2+ε*shift₀ a)| ≤ K*(ε^2+ε*t+t^3) := by
    have e := mul_le_mul_of_nonneg_left (h a w) he.le
    rw [goal] at e
    have eq (a : ℝ) : ε * |a| = |ε*a| := by rw [abs_mul,abs_of_pos he]
    rw [eq,mul_sub,mul_add,mul_add,mul_div_cancel₀ _ he.ne',
      mul_div_cancel₀ _ he.ne',mul_left_comm ε K,mul_add ε,mul_add ε,mul_div_cancel₀ _ he.ne',
      ← sq] at e
    exact e
  rw [div_lt_iff₀ he]
  linarith only [(abs_le.mp (bound i y)).2,(abs_le.mp (bound j z)).1,small i j,
    mul_le_mul_of_nonneg_right (step lt) (sq_nonneg t)]

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.step
#print axioms MHDFourCusp.MHD.General.OnePeak.fixed_size
#print axioms MHDFourCusp.MHD.General.OnePeak.fixed_order
