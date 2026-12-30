import MHDFourCusp.PeakCount

/-!
# Orderings with a fixed positive gap form a ten-element candidate set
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

variable {α : Type} [LinearOrder α] {p : Family → α} {i j k l : Family}

theorem Sequence4.injective (h : Sequence4 p i j k l)
    (all : ∀ a, a = i ∨ a = j ∨ a = k ∨ a = l) : Function.Injective p := by
  obtain ⟨a,b,c⟩ := h
  intro x y he
  rcases all x with hx|hx|hx|hx <;> rcases all y with hy|hy|hy|hy <;>
    subst x y <;> first | rfl | order

theorem Five.injective (h : Five p) : Function.Injective p := by
  rcases h with h|h|h|h|h <;> exact h.injective (by decide)

def encode (p : Family → Fin 4) : Key :=
  (p leftFast,p leftSlow,p rightSlow,p rightFast)

theorem decode_encode (p : Family → Fin 4) : decode (encode p) = p := by
  ext i
  cases i <;> rfl

theorem ten_count : Nat.card {r : Rank // Ten r} = 10 := by
  have b (k : Key) (h : accepted k) : Function.Bijective (decode k) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by decide⟩
    rcases h with l|r
    · exact l.injective
    exact r.injective
  let e : {r : Rank // Ten r} ≃ {k : Key // accepted k} :=
    { toFun := fun r => ⟨encode r.val,by unfold accepted; rw [decode_encode]; exact r.property⟩
      invFun := fun k => ⟨Equiv.ofBijective _ (b _ k.property),k.property⟩
      left_inv := by
        intro r
        apply Subtype.ext
        apply Equiv.ext
        exact congrFun (decode_encode r.val)
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans count_keys)

end MHDFourCusp.MHD.General.OnePeak
end

#print axioms MHDFourCusp.MHD.General.OnePeak.Sequence4.injective
#print axioms MHDFourCusp.MHD.General.OnePeak.Five.injective
#print axioms MHDFourCusp.MHD.General.OnePeak.decode_encode
#print axioms MHDFourCusp.MHD.General.OnePeak.ten_count
