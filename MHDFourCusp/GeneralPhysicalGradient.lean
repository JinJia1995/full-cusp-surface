import MHDFourCusp.GeneralPhysicalTrace

/-!
# Physical gradient on a common window with the same moving maximizer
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

def GradientEstimate (v : Development (Cauchy.problem S g)) (i : Family)
    (A β ε t₀ τ₀ X₀ : ℝ) (z : Angles) (xc : ℝ → ℝ) : Prop :=
  Tendsto xc (𝓝[<] τ₀) (𝓝 X₀) ∧
  ∀ t ∈ Ioo t₀ τ₀,
    let P := fun y => D db v.sol (event t y z)
    let row := Pressure.row (ε*gauge i β)
    event t (xc t) z ∈ v.dom ∧ |xc t-X₀| ≤ A*(τ₀-t) ∧
    ∀ y, |y-X₀| ≤ ε^6/A →
      let scale := ε*(τ₀-t)+|y-xc t|^((2:ℝ)/3)
      event t y z ∈ v.dom ∧ row (P y) ≤ row (P (xc t)) ∧
      (ε/A)/scale ≤ ‖P y‖ ∧ ‖P y‖ ≤ A*ε/scale

theorem UniformBounds.gradient (h : UniformBounds C A) (hc : (b,c₀) ∈ C)
    (he : 0 < ε) (row : e.ℓ = Pressure.row (gauge i β))
    (p : BranchGradient e v i b.w b.k ε c₀.lower c₀.upper c₀.drift t₀ τ₀ X₀ z xc) :
    GradientEstimate v i A β ε t₀ τ₀ X₀ z xc := by
  obtain ⟨_,_,_,_,_,_,lo,hi,move⟩ := h.estimates i b c₀ hc
  have eq : (e.scaled ε).ℓ = Pressure.row (ε*gauge i β) := by
    change ε⁻¹ • e.ℓ = _
    rw [row,Pressure.row,Pressure.row,mul_inv,smul_smul]
  refine ⟨p.1,?_⟩
  intro t ht P row₁
  obtain ⟨live,near,_,all⟩ := p.2 t ht
  refine ⟨live,near.trans (mul_le_mul_of_nonneg_right move (sub_nonneg.mpr ht.2.le)),?_⟩
  intro y hy scale
  have ds : 0 < scale := add_pos_of_pos_of_nonneg (mul_pos he (sub_pos.mpr ht.2))
    (Real.rpow_nonneg (abs_nonneg _) _)
  obtain ⟨mem,peak,lower,upper⟩ := all y (hy.trans (h.radius hc i ε))
  have low : ε/A ≤ c₀.lower*ε :=
    (show ε/A = (1/A)*ε by ring).trans_le (mul_le_mul_of_nonneg_right lo he.le)
  rw [eq] at peak
  exact ⟨mem,peak,(div_le_div_of_nonneg_right low ds.le).trans lower,
    upper.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hi he.le) ds.le)⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.UniformBounds.gradient
