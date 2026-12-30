import MHDFourCusp.GeneralPhysicalExponent

/-!
# The space-time residue has rank one and nonzero longitudinal pressure entry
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

/-- At every limiting state, the pressure entry detects the image line of
the full derivative. No minimization in the angular variable is needed. -/
theorem residue_rank {u : PressureRows.Args} {d : ℝ} {w : Angles}
    (hu : u.1 ∈ Ω) (fam : BranchFamily e d i u)
    (hw : 1/2 < numerator e u w) (hd : derivative e d u ≠ 0) :
    let L := residue e d u w
    L db p = (-numerator e u w / (length u.2 * derivative e d u)) * (gamma * u.1 p) ∧
    L db p ≠ 0 ∧ (∀ a, L a = covector e u a • L db) ∧
    Set.range L = Set.range (fun r : ℝ => r • physicalColumn e d u) := by
  intro L
  obtain ⟨_,_,_,_,pressure,_⟩ := fam
  let k := -numerator e u w / (length u.2 * derivative e d u)
  have nk : k ≠ 0 := div_ne_zero (neg_ne_zero.mpr ((by norm_num : (0:ℝ)<1/2).trans hw).ne')
    (mul_ne_zero (length_pos _).ne' hd)
  have along (a : Point) : L a = covector e u a • k • physicalColumn e d u := rfl
  have axis : L db = k • physicalColumn e d u := by rw [along,covector_db,one_smul]
  have entry : L db p = k * (gamma * u.1 p) := by
    rw [axis,PiLp.smul_apply,smul_eq_mul,pressure]
  have image (a : Point) : L a = covector e u a • L db := by rw [axis,along]
  refine ⟨entry,?_,image,?_⟩
  · rw [entry]
    exact mul_ne_zero nk (mul_ne_zero gamma_pos.ne' (show 0 < u.1 p from hu).ne')
  · ext y
    constructor
    · rintro ⟨a,rfl⟩
      exact ⟨covector e u a * k,by rw [along,smul_smul]⟩
    · rintro ⟨r,rfl⟩
      refine ⟨(r/k) • db,?_⟩
      rw [map_smul,axis,smul_smul,div_mul_cancel₀ _ nk]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.residue_rank
