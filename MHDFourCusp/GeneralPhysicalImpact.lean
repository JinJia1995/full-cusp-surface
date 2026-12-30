import MHDFourCusp.GeneralPhysicalResidue

/-!
# Optimal exponent and the exact nonzero pressure pole at each physical impact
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

/-- The cubic trace and rank-one derivative use the same physical state,
normal and branch. The pressure projection stays nonzero even at contacts
which are not local minima of the time graph. -/
theorem PhysicalLimits.sharp (h : PhysicalLimits v i e A β ε t₀ f g₀)
    (ha : 1 ≤ A) (he : 0 < ε) (z : Angles) :
    ∃ (B : ℝ) (u : PressureRows.Args) (xc : ℝ → ℝ),
      let d := gauge i β
      let L := residue e d u (angularGradient f z)
      1/A ≤ B ∧ B ≤ A ∧ u.1 = physicalTrace v (f z) z (g₀ z) ∧
      BranchFamily e d i u ∧
      SharpTrace (physicalTrace v (f z) z) (g₀ z) ((B^((1:ℝ)/3))⁻¹ • ε • e.vector u) ∧
      GradientEstimate v i A β ε t₀ (f z) (g₀ z) z xc ∧
      L db p ≠ 0 ∧ (∀ a, L a = covector e u a • L db) ∧
      Set.range L = Set.range (fun r : ℝ => r • physicalColumn e d u) ∧
      Tendsto (fun t => (f z-t) • fderiv ℝ v.sol (event t (xc t) z))
        (𝓝[<] (f z)) (𝓝 L) ∧
      Tendsto (fun t => (f z-t) * fderiv ℝ v.sol (event t (xc t) z) db p)
        (𝓝[<] (f z)) (𝓝 (L db p)) ∧
      (IsLocalMin f z → angularGradient g₀ z = u.2 ∧
        L db p = -(gamma*u.1 p)/(length u.2 * derivative e d u)) := by
  obtain ⟨B,u,R,xc,tr,grad,dir,_,hu,_,fam,lo,_,ne,_,lim,first⟩ := h z
  obtain ⟨_,nz,line,span⟩ := residue_rank hu fam lo ne
  refine ⟨B,u,xc,?_⟩
  intro d L
  have pole : Tendsto (fun t => (f z-t) * fderiv ℝ v.sol (event t (xc t) z) db p)
      (𝓝[<] (f z)) (𝓝 (L db p)) :=
    (coord p).continuous.continuousAt.tendsto.comp (lim.eval_const db)
  have sharp := tr.sharp ha he
  rw [dir] at sharp
  refine ⟨tr.1,tr.2.1,tr.2.2.2.2.1,fam,sharp,grad,nz,line,span,lim,pole,?_⟩
  intro localMin
  exact ⟨(first localMin).1,tendsto_nhds_unique pole (first localMin).2⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.PhysicalLimits.sharp
