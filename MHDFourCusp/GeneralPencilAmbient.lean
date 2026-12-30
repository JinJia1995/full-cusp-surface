import MHDFourCusp.GeneralSlabMaximal
import MHDFourCusp.GeneralEntranceContacts
import MHDFourCusp.RegularDevelopment

/-!
# Reading any physical datum in the ambient Cauchy system
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}

/-- This subtraction just changes the notation for the datum in the
ambient problem. No norm or support bound is used for the difference. -/
def remainder (ε : ℝ) (g : Cauchy.Datum) (x : PressureEnergy.Space) :=
  g (x 0) (fun j => x j.succ) - MHD.data ε (x 0)

theorem recover_datum (ε : ℝ) (g : Cauchy.Datum) :
    Cauchy.initial ε (asDatum (remainder ε g)) = g := by
  funext x y
  simp only [Cauchy.initial,asDatum,remainder,Cartesian.joinSpace_zero,Cartesian.joinSpace_succ]
  abel

/-- The domain is unchanged. In particular there is no assertion of
maximality for the larger state set. -/
def ambient (press : S ⊆ Ω) (ε : ℝ) (u : Development (Cauchy.problem S g)) :
    Development (perturbedProblem ε (remainder ε g)) where
  dom := u.dom
  sol := u.sol
  nonneg := u.nonneg
  relative := u.relative
  initial := u.initial
  segment := u.segment
  periodic := u.periodic
  shift := u.shift
  safe := fun _ hx => press (u.safe hx)
  trace := by
    unfold perturbedProblem
    rw [recover_datum]
    exact u.trace
  smooth := u.smooth
  solves := u.solves
  complete := u.complete

theorem ambient_same (press : S ⊆ Ω) (ε : ℝ) (u : Development (Cauchy.problem S g)) :
    (ambient press ε u).dom = u.dom ∧ (ambient press ε u).sol = u.sol := ⟨rfl,rfl⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.recover_datum
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.ambient_same
