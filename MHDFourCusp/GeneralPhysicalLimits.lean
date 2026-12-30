import MHDFourCusp.GeneralPhysicalGradient

/-!
# The three physical asymptotics along a common approach to each cusp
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
open CartesianEnergy.FiniteLimit (BranchTrace BranchGradient BranchFamily)
open PressureWord.Top.Joint.Fiber (physicalTrace pressureArgs angularGradient)
open PressureWord.Top.Joint.Fiber.Wave (length)
open PressureWord.Top.Joint.Fiber.Wave.Signed (numerator derivative residue)
open PressureRows (Eigen D db)
open CubeTrace (signedRealCubeRoot)
variable {A t₀ X₀ τ₀ B : ℝ} {b : PencilBounds} {c₀ : IncomingBounds}
    {e : Eigen} {Z : PressureWord.Q} {R₀ : State}
    {f g₀ : Angles → ℝ} {z : Angles} {xc : ℝ → ℝ}

/-- Physical estimates with one constant, one limiting state and one path.
The normal is (1, -x.2). The same x enters the rotated eigenvector,
the group velocity and the derivative in the residue. -/
def PhysicalLimits (v : Development (Cauchy.problem S g)) (i : Family) (e : Eigen)
    (A β ε t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  ∀ z, ∃ (B : ℝ) (x : PressureRows.Args) (R : State) (xc : ℝ → ℝ),
    let W := angularGradient T z
    let d := gauge i β
    TraceEstimate v A ε t₀ (T z) (Y z) z B x.1 R ∧
    GradientEstimate v i A β ε t₀ (T z) (Y z) z xc ∧
    R = ε • e.vector x ∧ R ≠ 0 ∧ x.1 ∈ Ω ∧ e.Regular x ∧ BranchFamily e d i x ∧
    1/2 < numerator e x W ∧ numerator e x W < 3/2 ∧ derivative e d x ≠ 0 ∧
    angularGradient Y z = x.2 + e.speed x • W ∧
    Tendsto (fun t => (T z-t) • fderiv ℝ v.sol (event t (xc t) z))
      (𝓝[<] (T z)) (𝓝 (residue e d x W)) ∧
    (IsLocalMin T z → angularGradient Y z = x.2 ∧
      Tendsto (fun t => (T z-t) * fderiv ℝ v.sol (event t (xc t) z) db MHD.p)
        (𝓝[<] (T z)) (𝓝 (-(gamma*x.1 MHD.p)/(length x.2 * derivative e d x))))

theorem IncomingSurface.physical_limits
    (a : IncomingSurface m v i b c₀ e β ε t₀ f g₀) (hb : β ∈ fields) (he : 0 < ε)
    (uniform : UniformBounds C A) (hc : (b,c₀) ∈ C) :
    PhysicalLimits v i e A β ε t₀ f g₀ := by
  obtain ⟨mag,_,_,_,_,_,Φ,F,G,L,_,main,_⟩ := a
  intro z
  obtain ⟨_,_,_,_,_,_,_,_,trace,_,path,grad,law,_⟩ := main.2 z
  obtain ⟨_,_,dir,_,nz,_,safe,reg,fam,lo,hi,_,ne,angle,limit,pressure⟩ := law
  exact ⟨_,_,_,path,uniform.trace hc hb he mag.signed trace,
    uniform.gradient hc he mag.signed grad,dir,nz,safe,reg,fam,lo,hi,ne,angle,limit,pressure⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingSurface.physical_limits
