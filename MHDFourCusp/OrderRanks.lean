import MHDFourCusp.OrderSchedule
import Mathlib.Data.Fintype.Perm

/-!
# All permutations and the least adjacent leading-time gap
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- A family of rank zero comes first. -/
abbrev Rank := Family ≃ Fin 4

theorem rank_count : Fintype.card Rank = 24 := by
  have card : Fintype.card Family = 4 := by decide
  rw [Fintype.card_equiv (Fintype.equivFinOfCardEq card),card]
  decide

def Strict (r : Rank) (α : Family → ℝ) : Prop := StrictMono (α ∘ r.symm)

def delta (r : Rank) (α : Family → ℝ) : ℝ :=
  min (α (r.symm 1)-α (r.symm 0))
    (min (α (r.symm 2)-α (r.symm 1)) (α (r.symm 3)-α (r.symm 2)))

variable {r : Rank} {α : Family → ℝ} {i j : Family}

theorem Strict.delta_pos (h : Strict r α) : 0 < delta r α :=
  lt_min (sub_pos.mpr (h (show (0:Fin 4) < 1 by decide)))
    (lt_min (sub_pos.mpr (h (show (1:Fin 4) < 2 by decide)))
      (sub_pos.mpr (h (show (2:Fin 4) < 3 by decide))))

theorem Strict.gap (h : Strict r α) (o : r i < r j) :
    delta r α ≤ α j - α i := by
  have edge (k : Fin 3) : delta r α ≤ α (r.symm k.succ) - α (r.symm k.castSucc) := by
    unfold delta
    fin_cases k
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  let k : Fin 3 := ⟨(r i).val,by omega⟩
  have hk : k.castSucc = r i := rfl
  have lt : k.succ ≤ r j := o
  have e : α (r.symm k.succ) ≤ α (r.symm (r j)) := h.monotone lt
  have p := (edge k).trans (sub_le_sub_right e (α (r.symm k.castSucc)))
  rwa [hk,r.symm_apply_apply,r.symm_apply_apply] at p

/-- The explicit equally spaced choice attains both endpoints. -/
def grid (r : Rank) (i : Family) := 19/20 + ((r i).val : ℝ)/30

theorem grid_band (r : Rank) (i : Family) : Band (grid r i) := by
  have ht : ((r i).val : ℝ) ≤ 3 := by exact_mod_cast (show (r i).val ≤ 3 by omega)
  have hn : 0 ≤ ((r i).val : ℝ) := by positivity
  unfold Band grid
  constructor <;> linarith

theorem grid_strict (r : Rank) : Strict r (grid r) := by
  intro i j hij
  simp only [Function.comp_apply,grid,r.apply_symm_apply]
  exact add_lt_add_left (div_lt_div_of_pos_right
    (Nat.cast_lt.mpr hij) (by norm_num : (0:ℝ) < 30)) _

theorem grid_delta (r : Rank) : delta r (grid r) = 1/30 := by
  simp only [delta,grid,r.apply_symm_apply,show (3:Fin 4).val = 3 from rfl]
  norm_num

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.rank_count
#print axioms MHDFourCusp.MHD.General.Prescribed.Strict.delta_pos
#print axioms MHDFourCusp.MHD.General.Prescribed.Strict.gap
#print axioms MHDFourCusp.MHD.General.Prescribed.grid_band
#print axioms MHDFourCusp.MHD.General.Prescribed.grid_strict
#print axioms MHDFourCusp.MHD.General.Prescribed.grid_delta
