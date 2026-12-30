import MHDFourCusp.GeneralVectorPressure
import MHDFourCusp.TiltedRestartedPressurePatch

/-!
# A pressure inverse at every actual interior root
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.GraphVector.Centered
open Cusp FullShear FullBoundary Set Filter Topology
open Divergence (Point)
open scoped ContDiff
variable {U : State} {W : Set State} {ρ : ℝ} {datum : Cauchy.Datum}
    {u : Development (Cauchy.problem W datum)}
open PressureRows (Chart CartesianJet Eigen pressureX pressureY jetAt forward)
open PressureWord (step)

def Branch (U : State) (e : Eigen) (κ : ℝ) :=
  ∀ x ∈ Metric.closedBall (U,0) (2*κ),
    e.Regular x ∧ ContDiffAt ℝ ∞ e.speed x ∧ ContDiffAt ℝ ∞ e.vector x

variable {e : Eigen} {κ : ℝ}

theorem Room.patch (room : Room U W ρ) {c : ℝ} (hSpec : Branch U e κ)
    (p : Divergence.Point) (hp : p ∈ u.dom) (ht : 0 < clock p)
    (hs : ContDiffAt ℝ ∞ u.sol p)
    (hd : 0 < pressureX e.ℓ (jetAt u.sol p))
    (hroom : dist (PressureRows.input e.ℓ (jetAt u.sol p)) (U,0) < 2*κ) :
    ∃ φ : Divergence.Scalar, let q := Chart.mk u.sol φ e
      let z := forward u.sol e.ℓ c p
      q.Patch c p ∧ PressureWord.Smooth q z ∧ q.graph z = p := by
  let z := forward u.sol e.ℓ c p
  have hSol : ∀ᶠ x in 𝓝 p, Divergence.SolvesAt u.sol x := by
    filter_upwards [u.nhds_of_pos hp ht,
      (isOpen_lt continuous_const (Cartesian.time 2).continuous).mem_nhds ht] with x hx hxt
    refine ⟨room.ambient (u.safe hx),?_⟩
    rw [MHD.residual_split]
    exact u.solves x hx hxt
  have hReg : ∀ᶠ v in 𝓝 (PressureRows.input e.ℓ (jetAt u.sol p)), e.Regular v := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr hroom)] with v hv
    exact (hSpec v (Metric.ball_subset_closedBall hv)).1
  obtain ⟨φ,hPatch,hφ⟩ := Chart.patch_of_smooth (n := ∞) e c (by decide) hs hSol hd hReg
  let q := Chart.mk u.sol φ e
  have hArgs : q.args z = PressureRows.input e.ℓ (jetAt u.sol p) :=
    hPatch.args_eq (hs.differentiableAt (by simp)) hd.ne'
  have hSpectral := hSpec (q.args z) (by rw [hArgs]; exact Metric.mem_closedBall.mpr hroom.le)
  exact ⟨φ,hPatch,⟨hPatch.valid,hPatch.center.symm ▸ hs,hφ,hSpectral.2.1,hSpectral.2.2⟩,
    hPatch.center⟩

end MHDFourCusp.MHD.GraphVector.Centered
end
#print axioms MHDFourCusp.MHD.GraphVector.Centered.Room.patch
