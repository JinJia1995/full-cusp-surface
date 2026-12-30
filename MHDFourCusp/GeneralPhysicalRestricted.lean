import MHDFourCusp.GeneralPhysicalSupport
import MHDFourCusp.GeneralPhysicalBall

/-!
# Formation on the relative open ball with fixed longitudinal support
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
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

open CartesianEnergy.Sobolev (supported supported_iff supported_closed)

theorem supported_complete (D : ℝ) (N : ℕ) : CompleteSpace ↥(supported N D) :=
  (supported_closed N D).completeSpace_coe

/-- Take D = 2 for the fixed support space of the formation theorem.
No change of the exponent, amplitude threshold or incoming constants is needed. -/
theorem PhysicalBall.restrict_support {A : ℝ}
    (h : PhysicalBall A m d d₀ τ x l N P β ε ρ φ prior) (hN : 2 ≤ N) (D : ℝ) :
  ∃ (b : Family → PencilBounds) (c : Family → IncomingBounds) (e : Family → PressureRows.Eigen),
    IsOpen (Metric.ball (0 : ↥(supported N D)) (ε^P)) ∧ (0 : ↥(supported N D)) ∈ Metric.ball (0 : ↥(supported N D)) (ε^P) ∧
    ∀ Z ∈ Metric.ball (0 : ↥(supported N D)) (ε^P),
      let ξ := representative (embed N Z.val)
      (∀ z : Space, D < |z 0| → ξ z = 0) ∧
      ContDiff ℝ (↑(N-2) : WithTop ℕ∞) ξ ∧ GraphStep.Periods ξ ∧
      (∀ z, Divergence.datumDiv ξ z = 0) ∧ ξ =ᵐ[volume] lift (embed N Z.val) ∧
      (∀ f, Continuous f → f =ᵐ[volume] lift (embed N Z.val) → f = ξ) ∧
      ∃ v : Development (Cauchy.problem (Metric.ball (background β) ρ) (cauchyDatum β φ ε ξ)),
      (∀ s z, v.sol (event 0 s z) = background β + ε • φ s + ξ (Cartesian.joinSpace 2 (s,z))) ∧
      ∃ T Y R t, RoofResult v β ε ρ d d₀ τ x T Y R ∧
        CompleteSlice v T Y t (regularSlice v β ρ) ∧ l-ε^50/2 ≤ t ∧ t ≤ l+ε^50 ∧
        Pairwise (fun i j => Disjoint (surface T Y i) (surface T Y j)) ∧
        (∀ i j, prior i j → ∃ y z, (∀ w, T i w ≤ T i y) ∧ T i y < T j z ∧ (∀ w, T j z ≤ T j w)) ∧
        (∀ i y, t = T i y → ∀ j, ¬prior j i) ∧
        ContDiff ℝ (m+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
        ∀ i, IncomingSurface m v i (b i) (c i) (e i) β ε (τ i-ε^50) (T i) (Y i) ∧
          PhysicalLimits v i (e i) A β ε (τ i-ε^50) (T i) (Y i) := by
  obtain ⟨b,c,e,_,zero,get⟩ := h
  refine ⟨b,c,e,Metric.isOpen_ball,?_,?_⟩
  · simpa only [Metric.mem_ball,dist_self] using zero
  intro Z hZ
  have mem : Z.val ∈ Metric.ball (0 : H N) (ε^P) := hZ
  exact ⟨(supported_iff hN Z.val).mp Z.property,get Z.val mem⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.supported_complete
#print axioms MHDFourCusp.MHD.General.Comparison.PhysicalBall.restrict_support
