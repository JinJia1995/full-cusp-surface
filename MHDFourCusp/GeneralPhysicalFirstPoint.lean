import MHDFourCusp.GeneralPhysicalGeometry
import MHDFourCusp.GeneralPhysicalImpact

/-!
# Unique family at a missing spatial point, allowing multiple minimizing families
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
open PressureWord.Top.Joint.Fiber (physicalTrace pressureArgs angularGradient)
open PressureWord.Top.Joint.Fiber.Wave (length)
open PressureWord.Top.Joint.Fiber.Wave.Signed (numerator derivative residue)
open PressureRows (Eigen D db)
open CubeTrace (signedRealCubeRoot)
variable {A t₀ X₀ τ₀ B : ℝ} {b : PencilBounds} {c₀ : IncomingBounds}
    {e : Eigen} {Z : PressureWord.Q} {R₀ : State}
    {f g₀ : Angles → ℝ} {z : Angles} {xc : ℝ → ℝ}
open CartesianEnergy.FiniteLimit (BranchFamily)
open PressureWord.Top.Joint.Fiber.Wave (length_pos)
open PressureWord.Top.Joint.Fiber.Wave.Signed (physicalColumn covector covector_db)

variable {t : ℝ} {D₀ : Set Point}

theorem CompleteSlice.missing_family (sl : CompleteSlice v T Y t D₀)
    (roof : RoofResult v β ε ρ d d₀ τ x T Y R) (miss : event t X₀ z ∉ v.dom) :
    ∃ i, t = T i z ∧ X₀ = Y i z ∧ IsLocalMin (T i) z ∧
      ∀ j, t = T j z → X₀ = Y j z → j = i := by
  obtain ⟨i,ht,hx⟩ := (sl.missing X₀ z).1.mp miss
  refine ⟨i,ht,hx,?_,?_⟩
  · exact Eventually.of_forall fun y => ht.ge.trans (sl.minimum.1 i y)
  · intro j hj hy
    by_contra ne
    have hi : event t X₀ z ∈ surface T Y i := ⟨z,by rw [ht,hx]⟩
    have h : event t X₀ z ∈ surface T Y j := ⟨z,by rw [hj,hy]⟩
    exact Set.disjoint_left.mp (roof.disjoint ne) h hi

/-- For the prescribed order the first layer loses exactly the minimizing
points of the right-going fast family. -/
theorem CompleteSlice.only_seven (sl : CompleteSlice v T Y t D₀)
    (first : ∀ i y, t = T i y → ∀ j : Family, ¬i.index < j.index) :
    (∃ y, t = T .rightFast y) ∧ (∀ i y, t = T i y → i = .rightFast) ∧
    ∀ a y, event t a y ∉ v.dom ↔ t = T .rightFast y ∧ a = Y .rightFast y := by
  have only (i y) (eq : t = T i y) : i = Family.rightFast := by
    have h := first i y eq .rightFast
    cases i <;> simp [Family.index] at h ⊢
  obtain ⟨i,y,hy⟩ := sl.minimum.2
  refine ⟨⟨y,(only i y hy) ▸ hy⟩,only,?_⟩
  intro a w
  rw [(sl.missing a w).1]
  constructor
  · rintro ⟨j,ht,hx⟩
    rw [← only j w ht]
    exact ⟨ht,hx⟩
  · exact fun h => ⟨.rightFast,h⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CompleteSlice.missing_family
#print axioms MHDFourCusp.MHD.General.Comparison.CompleteSlice.only_seven
