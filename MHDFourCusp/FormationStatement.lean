import MHDFourCusp.FormationContact
import MHDFourCusp.FormationHigher
import MHDFourCusp.FormationGeometry
import MHDFourCusp.TiltedRestart27Neighborhood
import MHDFourCusp.MaterialC1
import MHDFourCusp.RegularDevelopment

/-!
# Physical statements of the finite-order formation theorem

The quantities below refer only to the original development, the
plane times and positions, and one actual chart for each family.
In particular the time is the physical coordinate at every point
where a sign or a pressure identity is evaluated.
-/
set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.MHD.CartesianEnergy.Sobolev
open Cusp Set Filter Topology FullBoundary FiniteLimit
open FullAtlas (event)
open FullCover (Angles)
open FullSine (X)
open PressureEnergy (Point)
open PressureWord (Q)
open PressureRows (D db)
open PressureWord.Top.Joint.Fiber (Budget)
open PressureWord.Top.Joint.Fiber.Roof (since)
open PressureWord.Top.Joint.Collar (fixedEigen)
open MHDFourCusp.Cauchy (Admissible contacts SurfaceData Height TorusPeriodic Joined)
open scoped ContDiff

/-- Uniform constants for all data in the ball. -/
structure FourBounds where
  order : ℕ
  ten : 10 ≤ order
  B : ℝ
  budget : Family → Budget
  k : Family → ℝ
  M : Family → ℝ
  A : Family → ℝ
  H : Family → ℝ
  K : Family → ℝ
  lower : Family → ℝ
  upper : Family → ℝ
  drift : Family → ℝ
  positive : 0 < B ∧ ∀ i, 0 < k i ∧ 0 < A i ∧ 0 < H i ∧ 0 < K i ∧
    0 < lower i ∧ 0 < upper i ∧ 0 < drift i

variable {P₀ : Problem 2 State}

def Spacelike (r : ℝ) : Prop :=
  ∀ R : Height, Admissible R → ∀ z (u : State), u ∈ Metric.ball rest r →
    ∀ v : State, 1/128*‖v‖^2 ≤ metric u v v -
      ∑ j : Fin 3, fderiv ℝ (MHDFourCusp.Cauchy.top R) z (Divergence.dx j) *
        metric u (symbol j u v) v

def Equations (u : Development P₀) : Prop :=
  ∀ z ∈ u.dom, Divergence.magneticTrace (fderivWithin ℝ u.sol (world 2) z) = 0 ∧ (0 < clock z →
    ContDiffAt ℝ 1 u.sol z ∧ Divergence.SolvesAt u.sol z ∧ Divergence.divB u.sol z = 0 ∧
    (∀ k, MHD.physical (u.sol z) (fderiv ℝ u.sol z Divergence.dt)
      (Divergence.spatial u.sol z) k = 0) ∧
    (∀ i : Fin 3, Divergence.D Divergence.dt (Divergence.field u.sol (mag i)) z +
      Divergence.fluxDiv u.sol i z = 0))

def Boundary (u : Development P₀) (T Y : SurfaceData) (R : Height) (n : ℕ := 10) : Prop :=
  Admissible R ∧ ContDiff ℝ (n+1 : ℕ) (fun z : ℝ × Angles => R z.1 z.2) ∧
  MHDFourCusp.Cauchy.under R ⊆ u.dom ∧
  MHDFourCusp.Cauchy.face R ∩ frontier u.dom = contacts T Y ∧
  MHDFourCusp.Cauchy.face R \ u.dom = contacts T Y ∧ (∀ i z, R (Y i z) z = T i z) ∧
  ∀ z ∈ MHDFourCusp.Cauchy.under R, 0 < clock z → ContDiffAt ℝ 11 u.sol z

def FirstSlice (u : Development P₀) (T Y : SurfaceData) (t : ℝ) : Prop :=
  0 < t ∧ Joined.Minimum T t ∧ (∀ i y, t = T i y → i = Family.rightFast) ∧
  IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ clock p → clock p < b → p ∈ u.dom} t ∧
  (∀ x y, (event t x y ∉ u.dom ↔ ∃ i, t = T i y ∧ x = Y i y) ∧
    (event t x y ∉ u.dom ↔ t = T Family.rightFast y ∧ x = Y Family.rightFast y) ∧
    (event t x y ∉ u.dom → event t x y ∈ frontier u.dom)) ∧
  ∀ z, 0 ≤ clock z → clock z ≤ t → z ∉ contacts T Y →
    z ∈ u.dom ∧ (0 < clock z → ContDiffAt ℝ 5 u.sol z)

/-- The inverse, the terminal derivatives, the trace and the pole
are all supplied for the same pressure normalization and graph. -/
def CuspSurface (u : Development P₀) (i : Family) (c : FourBounds)
    (ε t₀ : ℝ) (T Y : Angles → ℝ) : Prop :=
  0 < t₀ ∧ TorusPeriodic T ∧ TorusPeriodic Y ∧
  (∀ z, T z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
    event (T z) (Y z) z ∈ frontier u.dom ∧ event (T z) (Y z) z ∉ u.dom ∧
    Tendsto (fun t => ((fixedEigen i).scaled ε).ℓ (D db u.sol (event t (Y z) z)))
      (𝓝[<] (T z)) atTop ∧
    Tendsto (fun t => ‖D db u.sol (event t (Y z) z)‖) (𝓝[<] (T z)) atTop) ∧
  ∃ (Φ : X → ℝ) (F : X → Q) (G : X → X →L[ℝ] Q) (L : Angles → ℝ) (offset : ℝ),
    IncomingAt u i (c.budget i) (c.k i) (c.M i) ε (c.A i) (c.H i) (c.K i) (c.lower i)
      (c.upper i) (c.drift i) t₀ T Y Φ F G L ∧
    PressureCoordinates u i (c.k i) ε T Y L Φ F offset ∧
    PressureNeighborhood u i ε T Y Φ F offset ∧
    Improved c.order ε T Y L Φ F ∧
    Contact u i (c.budget i) (c.k i) ε (c.lower i) (c.upper i) (c.drift i)
      t₀ T Y L (Φ ∘ since T) (fun y => (F (since T y)).1)

theorem cusp_surface {u : Development P₀} {i : Family} {c : FourBounds}
    {ε t₀ : ℝ} {T Y : Angles → ℝ} (he : 0 < ε) (ht : 0 < t₀) (st : ContDiff ℝ 10 T)
    (per : TorusPeriodic T) (per' : TorusPeriodic Y)
    (front : ∀ z, T z ∈ Icc (t₀+ε^50/2) (t₀+2*ε^50) ∧
      event (T z) (Y z) z ∈ frontier u.dom ∧ event (T z) (Y z) z ∉ u.dom ∧
      Tendsto (fun t => ((fixedEigen i).scaled ε).ℓ (D db u.sol (event t (Y z) z)))
        (𝓝[<] (T z)) atTop ∧
      Tendsto (fun t => ‖D db u.sol (event t (Y z) z)‖) (𝓝[<] (T z)) atTop)
    (incoming : IncomingOrder c.order u i (c.budget i) (c.k i) (c.M i) ε (c.A i) (c.H i) (c.K i)
      (c.lower i) (c.upper i) (c.drift i) t₀ T Y) :
    CuspSurface u i c ε t₀ T Y := by
  obtain ⟨Φ,F,G,L,h,gain⟩ := incoming
  obtain ⟨a,coords,nb⟩ := h.neighborhood he st
  exact ⟨ht,per,per',front,Φ,F,G,L,a,h,coords,nb,
    gain,
    h.contact he (c.positive.2 i).1 st per⟩

theorem CuspSurface.smooth {u : Development P₀} {i : Family} {c : FourBounds}
    {ε t₀ : ℝ} {T Y : Angles → ℝ} (h : CuspSurface u i c ε t₀ T Y) :
    ContDiff ℝ (c.order+1 : ℕ) T ∧ ContDiff ℝ (c.order+1 : ℕ) Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,gain,_⟩ := h
  exact ⟨gain.2.1,gain.2.2.1⟩

structure Formed (u : Development P₀) (c : FourBounds) (ε : ℝ) (τ x : Family → ℝ)
    (T Y : SurfaceData) (R : Height) (t : ℝ) : Prop where
  greatest : Greatest u
  domain : u.dom = unionDom P₀
  equations : Equations u
  boundary : Boundary u T Y R c.order
  order : Ordered T Y
  first : FirstSlice u T Y t
  expansion : ∀ i, Expansion i ε c.B (τ i) (x i) (T i) (Y i)
  cusps : ∀ i, CuspSurface u i c ε (τ i-ε^50) (T i) (Y i)

end MHDFourCusp.MHD.CartesianEnergy.Sobolev
end
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.cusp_surface
#print axioms MHDFourCusp.MHD.CartesianEnergy.Sobolev.CuspSurface.smooth
