import MHDFourCusp.PeakLists

/-!
# An exact cardinality check using the four rank values
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.OnePeak
open Cusp Set Filter Topology SingleBump
open Bump (ψ q)
open scoped ContDiff

open Prescribed (Rank)
open Family (leftFast leftSlow rightSlow rightFast)

abbrev Key := Fin 4 × Fin 4 × Fin 4 × Fin 4

def decode (k : Key) : Family → Fin 4
  | .leftFast => k.1
  | .leftSlow => k.2.1
  | .rightSlow => k.2.2.1
  | .rightFast => k.2.2.2

def accepted (k : Key) :=
  Five (decode k) ∨ Five (fun i => OrderDual.toDual (decode k i))

instance acceptedDec (k : Key) : Decidable (accepted k) := by
  unfold accepted Five Sequence4
  infer_instance

theorem count_keys : Fintype.card {k : Key // accepted k} = 10 := by
  decide +kernel

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.count_keys
