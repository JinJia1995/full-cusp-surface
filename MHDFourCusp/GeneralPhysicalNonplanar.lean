import MHDFourCusp.GeneralPhysicalRay
import MHDFourCusp.GeneralPhysicalBall

/-!
# Formation with simultaneous nonzero variations in both transverse directions
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology MeasureTheory
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event)
open PressureEnergy (Point Space)
open MHDFourCusp.Cauchy (SurfaceData Height TorusPeriodic)
open PressureWord.Top.Joint.Fiber (PencilBounds coreWidth coreWidth_pos)
open CartesianEnergy.Sobolev (H embed representative lift surface)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {d : PlaneBounds} {d₀ : Family → Localization.Profile} {β ε ρ l : ℝ}
    {τ x : Family → ℝ} {T Y : SurfaceData} {R : Height} {i j : Family}
    {φ : ℝ → State} {C : Set (PencilBounds × IncomingBounds)} {m N P : ℕ}
    {prior : Family → Family → Prop}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100

open CartesianEnergy.Sobolev (supported crossWave TransverseChange wave_changes small_crossWave)

/-- Keep the same constants, data class and first-slice conclusion. For each
fixed ε the amplitude of the smooth perturbation can be any sufficiently
small positive number. Both transverse variations occur on the actual trace. -/
theorem PhysicalBall.on_waves {A : ℝ}
    (h : PhysicalBall A m d d₀ τ x l N P β ε ρ φ prior) (hN : 2 ≤ N) :
  ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
    ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a ∧ ∃ Z ∈ Metric.ball (0 : H N) (ε^P),
      Z ≠ 0 ∧ Z ∈ supported N 2 ∧ representative (embed N Z) = a • crossWave ∧
      ∃ u : Development (Cauchy.problem (Metric.ball (background β) ρ)
          (cauchyDatum β φ ε (a • crossWave))),
      (∀ s z, u.sol (event 0 s z) = background β + ε • φ s +
        a • crossWave (Cartesian.joinSpace 2 (s,z))) ∧
      TransverseChange (fun z => u.sol (event 0 0 z)) ∧
      ∃ T Y R t, RoofResult u β ε ρ d d₀ τ x T Y R ∧
        CompleteSlice u T Y t (regularSlice u β ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        (∀ i j, prior i j → ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w)) ∧
        (∀ i y, t = T i y → ∀ j, ¬prior j i) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, IncomingSurface m u i (b i) (c i) (e i) β ε (τ i-ε^50) (T i) (Y i) ∧
          PhysicalLimits u i (e i) A β ε (τ i-ε^50) (T i) (Y i) := by
  obtain ⟨b,c,e,_,zero,solve⟩ := h
  have pos : 0 < ε^P := by simpa using zero
  refine ⟨b,c,e,?_⟩
  filter_upwards [small_crossWave hN pos] with a ha
  obtain ⟨pa,Z,hZ,nz,hs,eq⟩ := ha
  have get := solve Z hZ
  dsimp only at get
  rw [eq] at get
  obtain ⟨_,_,_,_,_,u,trace,rest⟩ := get
  refine ⟨pa,Z,hZ,nz,hs,eq,u,trace,?_,rest⟩
  have eqn : (fun z => u.sol (event 0 0 z)) =
      fun z => background β + ε • φ 0 + a • crossWave (Cartesian.joinSpace 2 (0,z)) :=
    funext (trace 0)
  rw [eqn]
  exact wave_changes _ pa

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.PhysicalBall.on_waves
