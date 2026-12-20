import StripNorm
import Cell

/-!
# Spatial derivatives on a fixed cell

The set includes the empty word. The time direction is excluded at
every order, even when the field being estimated is a time derivative.
-/
namespace Cusp.Cell
open StripNorm
noncomputable section

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def spatialWords (t : κ) (k : ℕ) : Finset (List κ) :=
  (words κ k).filter (fun α => t ∉ α)

theorem mem_spatialWords {t : κ} {k : ℕ} {α : List κ} :
    α ∈ spatialWords t k ↔ α.length ≤ k ∧ t ∉ α := by
  rw [spatialWords, Finset.mem_filter, mem_words]

end
end Cusp.Cell
