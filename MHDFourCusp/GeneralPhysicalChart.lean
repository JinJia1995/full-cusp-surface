import MHDFourCusp.GeneralPhysicalWindow
import MHDFourCusp.GeneralPhysicalJet

/-!
# A single incoming chart for all the physical asymptotics
-/
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 9800
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 1100
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open FullSine (X et ea)
open FullAtlas (event)
open PressureRows (Eigen Args db)
open PressureWord.Top.Joint.Fiber
open PressureWord.Top.Joint.Fiber.Roof (past since angle_in)
open PressureWord.Top.Joint.Fiber.Wave.Signed (derivative amplitude physicalColumn numerator covector residue)
open CartesianEnergy.FiniteLimit
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {v : Development (Cauchy.problem S g)}
    {i : Family} {n : ℕ} {b : PencilBounds} {c : IncomingBounds} {e : Eigen}
    {C : Set (PencilBounds × IncomingBounds)} {A B β ε t₀ : ℝ} {T Y L : Angles → ℝ}
    {Φ : X → ℝ} {F : X → PressureWord.Q} {G : X → X →L[ℝ] PressureWord.Q} {z : Angles}

/-- A physical chart with no hidden auxiliary fields. The variables are
(t, y, a) with t in physical time. All terminal data in ContactJet are
derivatives of these same functions f and q in PressureWindow. -/
def PhysicalChart (n : ℕ) (v : Development (Cauchy.problem S g)) (i : Family)
    (e : Eigen) (A β ε t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  let W := past T (-(ε^8)) (ε^8) (ε^50/16)
  ∃ (f : X → ℝ) (q : X → State) (L : Angles → ℝ) (D : ℝ),
    ContDiff ℝ (n+1 : ℕ) T ∧ ContDiff ℝ (n+1 : ℕ) Y ∧ ContDiff ℝ n L ∧
    ContDiffOn ℝ (n+1 : ℕ) f W ∧ ContDiffOn ℝ (n+1 : ℕ) q W ∧
    Cauchy.TorusPeriodic T ∧ Cauchy.TorusPeriodic Y ∧ Cauchy.TorusPeriodic L ∧
    (∀ x ∈ W, ∀ j : Fin 2, let y := (x.1,x.2.1+Pi.single j (2*Real.pi),x.2.2)
        y ∈ W ∧ f y = f x ∧ q y = q x) ∧
    PressureWindow v i β ε T L f q D ∧ ContactJet v i e A β ε t₀ T Y L f q

theorem IncomingSurface.physical_chart
    (h : IncomingSurface n v i b c e β ε t₀ T Y) (hb : β ∈ fields) (he : 0 < ε)
    (uniform : UniformBounds C A) (hc : (b,c) ∈ C) (st : ContDiff ℝ 10 T) :
    PhysicalChart n v i e A β ε t₀ T Y := by
  obtain ⟨mag,_,perT,perY,_,_,Φ,F,G,L,D,main,coords,_,gain,contact⟩ := h
  obtain ⟨smooth,t,y,_,_,field,pos⟩ := gain
  refine ⟨Φ ∘ since T,fun x => (F (since T x)).1,L,D,t,y,smooth,pos,field.fst,
    perT,perY,contact.2.2.2.1,contact.2.2.2.2.1,?_,?_⟩
  · exact pressure_window main coords contact he mag.signed
  · exact contact_jet main hb he uniform hc mag.signed st

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.IncomingSurface.physical_chart

