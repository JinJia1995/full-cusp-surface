import MHDFourCusp.PeakRank

/-!
# The five forward orderings and their reversals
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

def Sequence4 {α : Type} [LT α] (p : Family → α) (i j k l : Family) :=
  p i < p j ∧ p j < p k ∧ p k < p l

def Five {α : Type} [LT α] (p : Family → α) :=
  Sequence4 p leftSlow rightSlow leftFast rightFast ∨
  Sequence4 p leftSlow leftFast rightSlow rightFast ∨
  Sequence4 p leftFast leftSlow rightSlow rightFast ∨
  Sequence4 p leftFast leftSlow rightFast rightSlow ∨
  Sequence4 p leftFast rightFast leftSlow rightSlow

def Ten (r : Rank) :=
  Five r ∨ Five (fun i => OrderDual.toDual (r i))

/-- All strict comparisons are preserved. -/
def Preserves {α β : Type} [LT α] [LT β] (p : Family → α) (d : Family → β) :=
  ∀ i j, p i < p j → d i < d j

variable {α β : Type} [LinearOrder α] [LinearOrder β] {p : Family → α} {d : Family → β}

theorem Five.transfer (h : Five p) (g : Preserves p d) : Five d := by
  have c (i j k l) (s : Sequence4 p i j k l) : Sequence4 d i j k l :=
    ⟨g _ _ s.1,g _ _ s.2.1,g _ _ s.2.2⟩
  rcases h with h|h|h|h|h
  · exact .inl (c _ _ _ _ h)
  · exact .inr (.inl (c _ _ _ _ h))
  · exact .inr (.inr (.inl (c _ _ _ _ h)))
  · exact .inr (.inr (.inr (.inl (c _ _ _ _ h))))
  exact .inr (.inr (.inr (.inr (c _ _ _ _ h))))

theorem Preserves.reflect (h : Preserves p d) (hp : Function.Injective p) : Preserves d p := by
  intro i j lt
  rcases lt_trichotomy (p i) (p j) with a|a|a
  · exact a
  · exact (lt.ne (congrArg _ (hp a))).elim
  exact (lt.asymm (h _ _ a)).elim

theorem Preserves.injective (h : Preserves p d) (hp : Function.Injective p) :
    Function.Injective d := by
  intro i j e
  apply hp
  rcases lt_trichotomy (p i) (p j) with a|a|a
  · exact ((h _ _ a).ne e).elim
  · exact a
  exact ((h _ _ a).ne e.symm).elim

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Five.transfer
#print axioms MHDFourCusp.MHD.General.OnePeak.Preserves.reflect
#print axioms MHDFourCusp.MHD.General.OnePeak.Preserves.injective
