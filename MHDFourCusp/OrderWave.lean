import MHDFourCusp.OrderPrescribed
import MHDFourCusp.GeneralPhysicalPower

/-!
# One supported transverse wave for all rank assignments
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Comparison
open FullBoundary (Development)
open FullAtlas (event)
open FullCover (Angles)
open MHDFourCusp.Cauchy (SurfaceData)
open CartesianEnergy.Sobolev (H embed representative surface supported supported_iff)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 1150
variable {I : Family → Set ℝ} {a α σ : Family → ℝ} {s : Schedule}
    {l : Layout I a} {A C ε ρ t : ℝ} {d : PlaneBounds}
    {r : Rank} {T X : SurfaceData} {m N P : ℕ}

open CartesianEnergy.Sobolev (crossWave_ray crossWave crossWave_supported TransverseChange
  power_mem_ball wave_changes)

def choice (b : Fixed) (r : Rank) : Schedule := request b (grid r) (grid_band r)

theorem choice_balls (b : Fixed) (r : Rank)
    (h : exampleLayout.Realizes (choice b r) m N P d A ρ (1/30) ε)
    (he : 0 < ε) (hN : 2 ≤ N) :
    exampleLayout.Balls (choice b r) r m N P d A ρ ε := by
  rw [← grid_delta r] at h
  exact h.balls (grid_strict r) he hN

/-- One and the same element of the divergence-free Sobolev ball gives
both transverse variations for *every* order, without changing pressure. -/
def SharedWave (m N Q : ℕ) (d : PlaneBounds) (A ρ ε : ℝ) : Prop :=
  let ξ := ε^(Q+1) • crossWave
  ∃ Z ∈ Metric.ball (0 : H N) (ε^Q), Z ≠ 0 ∧ Z ∈ supported N 1 ∧
    representative (embed N Z) = ξ ∧ (∀ z, ξ z p = 0) ∧
    ∀ (b : Fixed) (r : Rank),
      TransverseChange (fun z => background 1 + ε • exampleLayout.datumFamily (choice b r) 0 +
        ξ (Cartesian.joinSpace 2 (0,z))) ∧
      exampleLayout.Solution (choice b r) r m d A ρ ε ξ

theorem wave_pressure (z : PressureEnergy.Space) : crossWave z p = 0 := by
  simp [crossWave,CartesianEnergy.Sobolev.pulse,PiLp.add_apply,PiLp.smul_apply,
    EuclideanSpace.single_apply,p,v,mag,S]

theorem wave_threshold (hN : 2 ≤ N) :
    ∃ ε₁ > (0:ℝ), ∀ ε ∈ Ioo (0:ℝ) ε₁, ∀ Q ≥ P,
      (∀ (b : Fixed) (r : Rank), exampleLayout.Balls (choice b r) r m N P d A ρ ε) →
      SharedWave m N Q d A ρ ε := by
  obtain ⟨W,scale⟩ := crossWave_ray hN
  refine ⟨1/(‖W‖+1),by positivity,?_⟩
  intro ε he Q hQ run
  have hmem := power_mem_ball W Q he.1 he.2
  have hp := pow_pos he.1 (Q+1)
  obtain ⟨_,eq,nz⟩ := scale (ε^(Q+1))
  refine ⟨_,hmem,nz hp,?_,eq,?_,?_⟩
  · apply (supported_iff hN _).mpr
    rw [eq]
    intro z hz
    rw [Pi.smul_apply,crossWave_supported z hz,smul_zero]
  · intro z
    simp [PiLp.smul_apply,wave_pressure]
  · intro b r
    have sol := (run b r Q hQ).2.2.1 _ hmem
    rw [eq] at sol
    exact ⟨wave_changes _ hp,sol⟩

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.choice_balls
#print axioms MHDFourCusp.MHD.General.Prescribed.wave_pressure
#print axioms MHDFourCusp.MHD.General.Prescribed.wave_threshold
