import Cell

/-!
# A test factor for a pair of faces

Multiplication by the two signed distances to the faces makes a test
function vanish on both. Each coordinate hyperplane has volume zero, so
the product is strictly positive almost everywhere on the cell.
-/
namespace Cusp.Reg
open Set Strip MeasureTheory

variable {n : ℕ}

theorem cell_ae_ne (lo up : Point n) (j : Fin (n+1)) (b : ℝ) :
    ∀ᵐ z ∂Cell.cellVolume lo up, z.val j ≠ b :=
  (ae_restrict_iff_subtype (p := fun z : Point n => z j ≠ b) measurableSet_Icc).mp
    (ae_restrict_of_ae (Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) j b))

theorem cell_cutoff (lo up : Point n) (j : Fin (n+1)) :
    ∃ χ : Point n → ℝ, ContDiff ℝ 1 χ ∧
      (∀ z ∈ Icc lo up, z j = lo j ∨ z j = up j → χ z = 0) ∧
      (∀ᵐ z ∂Cell.cellVolume lo up, 0 < χ z.val) ∧
      ∃ C : ℝ, ∀ z : Icc lo up, ‖χ z.val‖ ≤ C := by
  let χ := fun z : Point n => (z j - lo j) * (up j - z j)
  have coord : ContDiff ℝ 1 (fun z : Point n => z j) := contDiff_apply ℝ ℝ j
  have smooth : ContDiff ℝ 1 χ :=
    (coord.sub contDiff_const).mul (contDiff_const.sub coord)
  refine ⟨χ,smooth,?_,?_,?_⟩
  · intro z _ face
    rcases face with h | h <;> simp [χ,h]
  · filter_upwards [cell_ae_ne lo up j (lo j),cell_ae_ne lo up j (up j)] with z hl hu
    exact mul_pos (sub_pos.mpr (lt_of_le_of_ne (z.property.1 j) hl.symm))
      (sub_pos.mpr (lt_of_le_of_ne (z.property.2 j) hu))
  · obtain ⟨C,hC⟩ := (isCompact_Icc (a := lo) (b := up)).exists_bound_of_continuousOn
      smooth.continuous.continuousOn
    exact ⟨C,fun z => hC _ z.property⟩

end Cusp.Reg
