import MHDFourCusp.GeneralPhysicalBounds

/-!
# Uniform cusp ray and signed cube-root expansion with the true center state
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

def TraceEstimate (v : Development (Cauchy.problem S g)) (A ε t₀ τ₀ X₀ : ℝ)
    (z : Angles) (B : ℝ) (U R : State) : Prop :=
  1/A ≤ B ∧ B ≤ A ∧ ε/A ≤ ‖R‖ ∧ ‖R‖ ≤ A*ε ∧
  U = physicalTrace v τ₀ z X₀ ∧
  ∀ y, |y-X₀| ≤ ε^6/A →
    Tendsto (fun t => v.sol (event t y z)) (𝓝[<] τ₀) (𝓝 (physicalTrace v τ₀ z y)) ∧
    (∀ t ∈ Ioo t₀ τ₀, ‖v.sol (event t y z)-physicalTrace v τ₀ z y‖^3 ≤ A*|t-τ₀|) ∧
    ‖physicalTrace v τ₀ z y-U-
      ((B^((1:ℝ)/3))⁻¹ * signedRealCubeRoot (y-X₀)) • R‖ ≤ A*ε*|y-X₀|^(2/3:ℝ)

theorem UniformBounds.radius (h : UniformBounds C A) (hc : (b,c₀) ∈ C) (i : Family) (ε : ℝ) :
    ε^6/A ≤ coreWidth i b.k b.w.Δ*ε^6/64 := by
  calc
    _ = (1/A)*ε^6 := by ring
    _ ≤ (coreWidth i b.k b.w.Δ/64)*ε^6 :=
      mul_le_mul_of_nonneg_right (h.estimates i b c₀ hc).1 (by positivity)
    _ = _ := by ring

theorem UniformBounds.trace (h : UniformBounds C A) (hc : (b,c₀) ∈ C)
    (hb : β ∈ fields) (he : 0 < ε) (row : e.ℓ = Pressure.row (gauge i β))
    (tr : BranchTrace e v i b.w b.k ε c₀.trace c₀.ray c₀.modulus t₀ f X₀ z B Z R₀) :
    TraceEstimate v A ε t₀ (f z) X₀ z B Z.1 R₀ := by
  have pos := zero_lt_one.trans_le h.large
  obtain ⟨_,low,up,fee,ray,modulus,_⟩ := h.estimates i b c₀ hc
  obtain ⟨op,_,_,⟨_,down,high⟩,all⟩ := tr
  rw [row] at down
  have lower : ε/A ≤ ‖R₀‖ := (div_le_iff₀ pos).mpr
    ((down.trans (mul_le_mul_of_nonneg_right (h.row i β hb) (norm_nonneg _))).trans_eq (mul_comm _ _))
  have read (y) (hy : |y-X₀| ≤ ε^6/A) := all y (hy.trans (h.radius hc i ε))
  refine ⟨low.trans op.1,op.2.trans up,lower,high.trans (mul_le_mul_of_nonneg_right ray he.le),?_,?_⟩
  · have bound := (read X₀ (by rw [sub_self,abs_zero]; positivity)).2.2
    have root : signedRealCubeRoot 0 = 0 := (CubeTrace.root_unique (by norm_num : (0:ℝ)^3=0)).symm
    rw [sub_self,root,mul_zero,zero_smul,sub_zero,abs_zero,Real.zero_rpow (by norm_num),
      mul_zero] at bound
    exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm bound (norm_nonneg _)))).symm
  intro y hy
  obtain ⟨lim,speed,err⟩ := read y hy
  exact ⟨lim,fun t ht => (speed t ht).trans (mul_le_mul_of_nonneg_right modulus (abs_nonneg _)),
    err.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right fee he.le) (by positivity))⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.UniformBounds.radius
#print axioms MHDFourCusp.MHD.General.Comparison.UniformBounds.trace
