import MHDFourCusp.GeneralWaveRange
import MHDFourCusp.GeneralIncomingSurface

/-!
# Fixed and differentiated limits across the entire incoming window
-/
set_option autoImplicit false
set_option maxHeartbeats 540000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullSine (X)
open FullAtlas (event)
open PressureEnergy (Point Space)
open PressureRows (Eigen label)
open PressureWord (Q)
open PressureWord.Top.Joint.Fiber (PencilBounds MeasuredPencil coreWidth ambient remainder)
open PressureWord.Top.Joint.Fiber.Roof (since attach)
open PressureWord.Top.Joint.EntryEnergy (FamilyBounds)
open CartesianEnergy.FiniteLimit
open MHDFourCusp.Cauchy (TorusPeriodic)
open scoped ContDiff
variable {S : Set State} {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
  {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
  {i : Family} {b : PencilBounds} {e : Eigen} {n : ℕ}
  {β ε ρ W τ x D : ℝ} {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T Y : Angles → ℝ}
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1024

theorem SurfaceAt.live_data (h : SurfaceAt u β ε ρ W v i b e τ x S₁ Y₁ T Y)
    (z : Angles) (y : ℝ) (hy : |y-Y z| ≤ coreWidth i b.k b.w.Δ*ε^6/64)
    (t : ℝ) (ht : t ∈ Ioo (τ-ε^50) (T z)) :
    let p := event t y z
    p ∈ v.dom ∧ DifferentiableAt ℝ v.sol p ∧
    Tendsto (fun j => (u j).sol p) along (𝓝 (v.sol p)) ∧
    Tendsto (fun j => fderiv ℝ (u j).sol p) along (𝓝 (fderiv ℝ v.sol p)) := by
  have ht' := h.start.trans ht.1
  have hw : |y-Y z| ≤ windowWidth i b ε/2 := by
    unfold windowWidth
    linarith only [hy]
  have live := (h.columns.cover z y hw t ⟨ht'.le,ht.2⟩).reached
  have stamp : 0 < Cartesian.time 2 (event t y z) := ht'.trans_eq (FullAtlas.time_event _ _ _).symm
  have regular := live.2.2.2 stamp
  exact ⟨live.1,regular.2.2.1.differentiableAt (by decide),live.2.2.1,regular.2.2.2.2.1⟩

/-- The constants are chosen before the amplitude and the perturbation. -/
def IncomingReady (i : Family) (b : PencilBounds) (c : IncomingBounds) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ {β ρ W τ x D : ℝ} {e : Eigen} {S : Set State}
    {g₀ : Cauchy.Datum} {g₁ : ℕ → Cauchy.Datum}
    {u : ∀ j, Development (Cauchy.problem S (g₁ j))} {v : Development (Cauchy.problem S g₀)}
    {S₁ : ℕ → Angles → ℝ} {Y₁ : ℕ → Angles → Point} {T Y : Angles → ℝ},
    β ∈ fields → S ⊆ Ω → 0 ≤ D → e.Magnetosonic i (background β) (gauge i β) →
    PressureWord.Top.Joint.Fiber.Wave.Signed.Oriented i e (background β) b.M ε →
    SurfaceAt u β ε ρ W v i b e τ x S₁ Y₁ T Y →
    (∀ j, MeasuredPencil (u j) i b e β ε τ x (n+7) D (S₁ j) (Y₁ j)) →
    IncomingSurface n v i b c e β ε (τ-ε^50) T Y

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.SurfaceAt.live_data
