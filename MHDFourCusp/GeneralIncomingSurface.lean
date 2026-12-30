import MHDFourCusp.GeneralFormationGeometry
import MHDFourCusp.GeneralCapSurface
import MHDFourCusp.GeneralStripContact
import MHDFourCusp.GeneralStripNeighborhood
import MHDFourCusp.GeneralStripHigher

/-!
# Incoming surfaces in physical variables for any finite order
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

structure IncomingBounds where
  trace : ℝ
  ray : ℝ
  modulus : ℝ
  lower : ℝ
  upper : ℝ
  drift : ℝ
  positive : 0 < trace ∧ 0 < ray ∧ 0 < modulus ∧ 0 < lower ∧ 0 < upper ∧ 0 < drift

/-- All fields, derivatives and limits refer to the original solution and a single
contact parameterization. The normalization uses the magnetic background β. -/
def IncomingSurface (n : ℕ) (v : Development (Cauchy.problem S g₀)) (i : Family)
    (b : PencilBounds) (c : IncomingBounds) (e : Eigen) (β ε t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  e.Magnetosonic i (background β) (gauge i β) ∧ 0 < t₀ ∧
  TorusPeriodic T ∧ TorusPeriodic Y ∧
  (∀ z, T z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50)) ∧ Vertical v e ε T Y ∧
  ∃ (Φ : X → ℝ) (F : X → PressureWord.Q) (G : X → X →L[ℝ] PressureWord.Q) (L : Angles → ℝ) (offset : ℝ),
    BranchIncomingAt e (background β) (gauge i β) v i b.w b.k b.M ε c.trace c.ray c.modulus
      c.lower c.upper c.drift t₀ T Y Φ F G L ∧
    BranchCoordinates e (gauge i β) v i b.k ε T Y L Φ F offset ∧
    BranchNeighborhood e (gauge i β) v ε T Y Φ F offset ∧
    Improved n ε T Y L Φ F ∧
    BranchContact e (gauge i β) v i b.w b.k ε c.lower c.upper c.drift
      t₀ T Y L (Φ ∘ since T) (fun y => (F (since T y)).1)

theorem IncomingSurface.smooth {c : IncomingBounds} {t₀ : ℝ}
    (a : IncomingSurface n v i b c e β ε t₀ T Y) :
    ContDiff ℝ (n+1 : ℕ) T ∧ ContDiff ℝ (n+1 : ℕ) Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,gain,_⟩ := a
  exact ⟨gain.2.1,gain.2.2.1⟩

theorem SurfaceAt.incoming (h : SurfaceAt u β ε ρ W v i b e τ x S₁ Y₁ T Y)
    (hb : β ∈ fields) (he : 0 < ε) (mag : e.Magnetosonic i (background β) (gauge i β))
    {c : IncomingBounds}
    (hit : BranchOrder e (background β) (gauge i β) n v i b.w b.k b.M ε c.trace c.ray
      c.modulus c.lower c.upper c.drift (τ-ε^50) T Y) :
    IncomingSurface n v i b c e β ε (τ-ε^50) T Y := by
  obtain ⟨Φ,F,G,L,h₁,gain⟩ := hit
  obtain ⟨a,coords,nb⟩ := h₁.neighborhood he h.located.smooth
  exact ⟨mag,h.start,h.columns.periodic,h.located.periodic,h.columns.time,h.vertical,
    Φ,F,G,L,a,h₁,coords,nb,gain,
    h₁.contact he (gauge_ne i hb) mag.signed b.curve h.located.smooth h.columns.periodic⟩

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingSurface.smooth
#print axioms MHDFourCusp.MHD.General.Comparison.SurfaceAt.incoming
