import MHDFourCusp.PeakTimes

/-!
# Prescribed offsets separate the actual surfaces at independent angles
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

def Before (T : SurfaceData) (i j : Family) (h : ℝ) :=
  ∃ y z, (∀ w, T i w ≤ T i y) ∧ (∀ w, T j z ≤ T j w) ∧ h < T j z - T i y

theorem before {T : SurfaceData} {i j : Family} {h : ℝ}
    (hp : ∀ i, TorusPeriodic (T i)) (hc : ∀ i, Continuous (T i))
    (g : ∀ y z, h < T j z - T i y) : Before T i j h := by
  obtain ⟨_,y,a⟩ := (hp i).extremal (hc i)
  obtain ⟨z,_,b⟩ := (hp j).extremal (hc j)
  exact ⟨y,z,fun w => (a w).2,fun w => (b w).1,g y z⟩

theorem Before.gap {T : SurfaceData} {i j : Family} {h : ℝ}
    (p : Before T i j h) (y z : FullCover.Angles) : h < T j z - T i y := by
  obtain ⟨_,_,hi,hj,lt⟩ := p
  exact lt.trans_le (sub_le_sub (hj z) (hi y))

def Bounded (d : Family → ℝ) (D ε K : ℝ) (T : SurfaceData) : Prop :=
  (∀ i y, |T i y - (τ₀/ε+D+d i)| ≤ K*Real.sqrt ε) ∧
    ∀ i j, d i < d j → Before T i j ((d j-d i)/2)

theorem small_sqrt (d : Family → ℝ) (K : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ e > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) e,
      Real.sqrt ε ∈ Icc 0 r ∧ ε ≤ Real.sqrt ε ∧
      ∀ i j, d i < d j → 4*K*Real.sqrt ε < d j-d i := by
  have h : ∀ᶠ ε in 𝓝 (0:ℝ), ∀ i j, d i < d j → 4*K*Real.sqrt ε < d j-d i := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases lt : d i < d j
    · have f : Continuous (fun x => 4*K*Real.sqrt x) := continuous_const.mul Real.continuous_sqrt
      have g : ∀ᶠ ε in 𝓝 (0:ℝ), 4*K*Real.sqrt ε < d j-d i :=
        f.continuousAt.eventually_lt continuousAt_const (by simpa using sub_pos.mpr lt)
      exact g.mono fun _ a _ => a
    exact Eventually.of_forall fun _ l => (lt l).elim
  have b : ∀ᶠ ε in 𝓝 (0:ℝ), Real.sqrt ε < r :=
    Real.continuous_sqrt.continuousAt.eventually_lt continuousAt_const (by simpa using hr)
  obtain ⟨e,he,le,ok⟩ := right_interval (h.and b)
  refine ⟨e,he,?_⟩
  intro ε hε
  obtain ⟨a,g⟩ := ok ε (Ioo_subset_Icc_self hε)
  have hr := hε.2.trans_le le
  refine ⟨⟨Real.sqrt_nonneg _,g.le⟩,?_,a⟩
  rw [Real.le_sqrt hε.1.le hε.1.le,sq]
  exact mul_le_of_le_one_right hε.1.le hr.le

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.before
#print axioms MHDFourCusp.MHD.General.OnePeak.Before.gap
#print axioms MHDFourCusp.MHD.General.OnePeak.small_sqrt
