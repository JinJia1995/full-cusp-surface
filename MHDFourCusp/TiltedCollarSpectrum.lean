import MHDFourCusp.UniformLocal
import MHDFourCusp.TiltedChartWallPhysical
import MHDFourCusp.PressureSmoothPacked

/-!
# A common physical spectral ball for the four fixed pressure rows

The branch is chosen at rest before choosing the amplitude. The selection
radius alone gives differentiability, not smoothness. We therefore also
shrink inside the neighborhood supplied by the simple eigenpair theorem.
-/
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
open Cusp Set Filter Topology
open PressureRows (Chart Args Eigen Axis)
open Terminal (fixedSelection)
open scoped ContDiff

abbrev fixedEigen (i : Family) := (fixedSelection i).e
def spectralBall (κ : ℝ) : Set Args := Metric.closedBall (MHD.rest,0) (2*κ)

theorem spectralBall_compact (κ : ℝ) : IsCompact (spectralBall κ) :=
  isCompact_closedBall _ _

/-- This is the actual signed row used by both the collar cylinder
and the fixed physical wall, not just a proportional covector. -/
theorem fixed_row (i : Family) {ε : ℝ} (he : 0 < ε) :
    ((fixedEigen i).scaled ε).ℓ = Pressure.row (ε * Pressure.slope i) :=
  ((fixedSelection i).branch.scale he.ne').signed

theorem fixed_row_norm (i : Family) {ε : ℝ} (he : 0 < ε) :
    ‖((fixedEigen i).scaled ε).ℓ‖ = ‖(fixedEigen i).ℓ‖ / ε := by
  rw [fixed_row i he,GraphVector.FixedWall.row_norm i he,(fixedSelection i).branch.signed]

/-- Keep a common bound for the coefficients occurring in the *value*
equation. Derivatives of the branch do not appear in this bound. -/
structure Spectrum (κ H : ℝ) : Prop where
  pos : 0 < κ
  small : κ ≤ 1
  cost : 0 < H
  ambient : ∀ v ∈ spectralBall κ, v.1 ∈ Ω
  radius : ∀ i, ∀ v ∈ spectralBall κ, dist v (MHD.rest,0) < (fixedSelection i).r
  spec : ∀ i, ∀ v ∈ spectralBall κ, (fixedEigen i).Regular v ∧
    ContDiffAt ℝ ∞ (fixedEigen i).speed v ∧ ContDiffAt ℝ ∞ (fixedEigen i).vector v
  row : ∀ i, ‖(fixedEigen i).ℓ‖ ≤ H
  speed : ∀ i, ∀ v ∈ spectralBall κ, |(fixedEigen i).speed v| ≤ H
  pencil : ∀ i, ∀ v ∈ spectralBall κ, ‖(fixedEigen i).M v‖ ≤ H
  transverse : ∀ j, ∀ v ∈ spectralBall κ, ‖MHD.transverse j v.1‖ ≤ H

theorem Spectrum.contains {κ H : ℝ} (s : Spectrum κ H) :
    Metric.closedBall (MHD.rest,0) κ ⊆ spectralBall κ :=
  Metric.closedBall_subset_closedBall (by linarith only [s.pos])

private theorem common_bound {ι : Type} [Finite ι] (f : ι → ℝ) :
    ∃ B : ℝ, ∀ i, f i ≤ B := by
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  exact ⟨B,fun i => hB (Set.mem_range_self i)⟩

theorem common_spectrum : ∃ κ H : ℝ, Spectrum κ H := by
  let o : Args := (MHD.rest,0)
  obtain ⟨B,hB⟩ := common_bound (fun i : Family =>
    ‖(fixedEigen i).ℓ‖ + |(fixedEigen i).speed o| + ‖(fixedEigen i).M o‖)
  obtain ⟨D,hD⟩ := common_bound (fun j : Axis => ‖MHD.transverse j MHD.rest‖)
  let H := 1 + max B D
  have hb : B < H := by unfold H; linarith only [le_max_left B D]
  have hd : D < H := by unfold H; linarith only [le_max_right B D]
  have hH : 0 < H := ((norm_nonneg _).trans (hD 0)).trans_lt hd
  have row (i : Family) : ‖(fixedEigen i).ℓ‖ ≤ H := by
    linarith only [hB i,hb,abs_nonneg ((fixedEigen i).speed o),norm_nonneg ((fixedEigen i).M o)]
  have branches (i : Family) : ∀ᶠ v in 𝓝 o,
      dist v o < (fixedSelection i).r ∧ (fixedEigen i).Regular v ∧
      ContDiffAt ℝ ∞ (fixedEigen i).speed v ∧ ContDiffAt ℝ ∞ (fixedEigen i).vector v ∧
      |(fixedEigen i).speed v| ≤ H ∧ ‖(fixedEigen i).M v‖ ≤ H := by
    have eig := (fixedSelection i).branch.smooth
    have hs : ContinuousAt (fixedEigen i).speed o := eig.self_of_nhds.1.continuousAt
    have hm : ContinuousAt (fixedEigen i).M o :=
      (pencil_smooth MHD.rest rest_oblique.1 0).continuousAt.sub (hs.smul continuousAt_const)
    have sp : |(fixedEigen i).speed o| < H := by
      linarith only [hB i,hb,norm_nonneg (fixedEigen i).ℓ,norm_nonneg ((fixedEigen i).M o)]
    have mat : ‖(fixedEigen i).M o‖ < H := by
      linarith only [hB i,hb,norm_nonneg (fixedEigen i).ℓ,abs_nonneg ((fixedEigen i).speed o)]
    filter_upwards [Metric.ball_mem_nhds o (fixedSelection i).radius,eig,
      hs.abs.eventually_lt continuousAt_const sp,hm.norm.eventually_lt continuousAt_const mat]
      with v hv hv' h₁ h₂
    exact ⟨Metric.mem_ball.mp hv,hv'.2.2.1,hv'.1,hv'.2.1,h₁.le,h₂.le⟩
  have trans (j : Axis) : ∀ᶠ v in 𝓝 o, ‖MHD.transverse j v.1‖ ≤ H := by
    have cont : ContinuousAt (fun v : Args => MHD.transverse j v.1) o :=
      (symbol_smooth j.succ rest_oblique.1).continuousAt.comp (f := fun v : Args => v.1)
        (continuousAt_fst (p := o))
    exact (cont.norm.eventually_lt continuousAt_const ((hD j).trans_lt hd)).mono fun _ h => h.le
  have dom : ∀ᶠ v in 𝓝 o, v.1 ∈ Ω :=
    (continuous_fst.tendsto _).eventually (domain_open.mem_nhds rest_oblique.1)
  obtain ⟨r,hr,ball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (dom.and ((eventually_all.mpr branches).and (eventually_all.mpr trans)))
  let κ := min 1 (r/2)
  have inside : spectralBall κ ⊆ Metric.closedBall o r :=
    Metric.closedBall_subset_closedBall (by unfold κ; linarith only [min_le_right (1:ℝ) (r/2)])
  refine ⟨κ,H,by unfold κ; positivity,min_le_left _ _,hH,fun _ hv => (ball (inside hv)).1,
    fun i _ hv => ((ball (inside hv)).2.1 i).1,?_,row,
    fun i _ hv => ((ball (inside hv)).2.1 i).2.2.2.2.1,
    fun i _ hv => ((ball (inside hv)).2.1 i).2.2.2.2.2,
    fun j _ hv => (ball (inside hv)).2.2 j⟩
  intro i v hv
  obtain ⟨_,reg,speed,vector,_⟩ := (ball (inside hv)).2.1 i
  exact ⟨reg,speed,vector⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Collar
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.fixed_row
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Collar.common_spectrum
