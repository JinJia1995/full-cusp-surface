import EulerMatrices

/-!
# The two acoustic branches of isentropic Euler

We write the sound speed as κ q and use q and the Cartesian velocity
components as the state. The covector of a graph has components (1,-k).
The sign s chooses the acoustic speed. The orientation of the eigenvector
makes the derivative of either selected speed negative.
-/
namespace Cusp.Euler
open Cartesian
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ}

def len (k : Fin n → ℝ) : ℝ := Real.sqrt (1 + ∑ i, (k i)^2)

def normal (k : Fin n → ℝ) : State n :=
  unit (some 0) - ∑ i, k i • unit (some i.succ)

def speed (κ s : ℝ) (p : State n × (Fin n → ℝ)) : ℝ :=
  p.1 (some 0) - (∑ i, p.2 i * p.1 (some i.succ)) + s * (κ * p.1 none) * len p.2

def pol (s : ℝ) (p : State n × (Fin n → ℝ)) : State n :=
  (-s) • unit none - (len p.2)⁻¹ • normal p.2

def matrix (κ s : ℝ) (p : State n × (Fin n → ℝ)) : State n →L[ℝ] State n :=
  C κ 0 p.1 - (∑ i, p.2 i • C κ i.succ p.1) -
    speed κ s p • ContinuousLinearMap.id ℝ _

def symbols (n : ℕ) (κ s : ℝ) : Normal.Symbols (Fin n) (State n) where
  R := pol s
  Λ := speed κ s
  M := matrix κ s
  D := fun i => C κ i.succ
  ℓ := (-s) • proj none

def states (n : ℕ) : Set (State n) := {U | 0 < U none}

end
end Cusp.Euler
