import MHDFourCusp.GeneralPhysicalFirstPoint

/-!
# Reading the pressure pole from the first missing time, position graph and left trace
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

/-- At a missing point the angular coordinate of the normal is known from
the position graph alone. The relevant family is unique at this point,
even if other families have the same first time elsewhere. -/
theorem CompleteSlice.pressure_at_missing {t : ℝ} {D₀ : Set Point}
    {E : Family → Eigen}
    (sl : CompleteSlice v T Y t D₀) (roof : RoofResult v β ε ρ d d₀ τ x T Y R)
    (limits : ∀ i, PhysicalLimits v i (E i) A β ε (τ i-ε^50) (T i) (Y i))
    (ha : 1 ≤ A) (he : 0 < ε) (miss : event t X₀ z ∉ v.dom) :
    ∃ i, t = T i z ∧ X₀ = Y i z ∧ (∀ j, t = T j z → X₀ = Y j z → j = i) ∧
    ∃ (B : ℝ) (xc : ℝ → ℝ),
      let U := physicalTrace v t z X₀
      let K := angularGradient (Y i) z
      let c := -(gamma * U p) / (length K * derivative (E i) (gauge i β) (U,K))
      1/A ≤ B ∧ B ≤ A ∧ BranchFamily (E i) (gauge i β) i (U,K) ∧
      SharpTrace (physicalTrace v t z) X₀ ((B^((1:ℝ)/3))⁻¹ • ε • (E i).vector (U,K)) ∧
      GradientEstimate v i A β ε (τ i-ε^50) t X₀ z xc ∧ c ≠ 0 ∧
      Tendsto (fun s => (t-s) * fderiv ℝ v.sol (event s (xc s) z) db p)
        (𝓝[<] t) (𝓝 c) := by
  obtain ⟨i,ht,hx,hmin,unique⟩ := sl.missing_family roof miss
  refine ⟨i,ht,hx,unique,?_⟩
  subst t X₀
  obtain ⟨B,u,path,lo,hi,hu,fam,sharp,grad,nz,_,_,_,pole,first⟩ :=
    (limits i).sharp ha he z
  obtain ⟨angle,eq⟩ := first hmin
  refine ⟨B,path,?_⟩
  dsimp only
  rw [← hu,angle]
  rw [eq] at nz pole
  exact ⟨lo,hi,fam,sharp,grad,nz,pole⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.CompleteSlice.pressure_at_missing
