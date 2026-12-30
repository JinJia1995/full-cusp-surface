import MHDFourCusp.FieldRounded

/-!
# Reciprocals with a checked exclusion of zero
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {x y : ℝ}

theorem reciprocal_range {l r : ℤ} (hl : 0 < l)
    (h : (l : ℝ) ≤ grid*x ∧ grid*x ≤ (r : ℝ)) :
    ((grid*grid/r : ℤ) : ℝ) ≤ grid*x⁻¹ ∧
      grid*x⁻¹ ≤ ((-(-(grid*grid)/l) : ℤ) : ℝ) := by
  have g := grid_pos
  have hp : 0 < (l : ℝ) := by exact_mod_cast hl
  have hx := hp.trans_le h.1
  have hy := hx.trans_le h.2
  have hz : 0 < r := by exact_mod_cast hy
  have lo := floor_ratio (grid*grid) r hz
  have hi := floor_ratio (-(grid*grid)) l hl
  rw [Int.cast_mul] at lo
  rw [Int.cast_neg,Int.cast_mul] at hi
  rw [Int.cast_neg,show (grid:ℝ)*x⁻¹ = (grid:ℝ)*grid/(grid*x) by
    rw [mul_div_mul_left _ _ g.ne',div_eq_mul_inv]]
  exact ⟨((le_div_iff₀ hy).mpr lo).trans (div_le_div_of_nonneg_left (by positivity) hx h.2),
    (div_le_div_of_nonneg_left (by positivity) hp h.1).trans
      ((div_le_iff₀ hp).mpr (by linarith only [hi]))⟩

def Enclosure.positiveRecip (c : Enclosure x) : Enclosure x⁻¹ :=
  ⟨grid*grid/c.hi,-(-(grid*grid)/c.lo),c.valid && decide (0 < c.lo),by
    intro h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact reciprocal_range h.2 (c.sound h.1)⟩

def Enclosure.inv (c : Enclosure x) : Enclosure x⁻¹ :=
  if 0 < c.lo then c.positiveRecip
  else c.neg.positiveRecip.neg.change (by rw [inv_neg,neg_neg])

def Enclosure.div (c : Enclosure x) (d : Enclosure y) : Enclosure (x/y) :=
  (c.mul d.inv).change (div_eq_mul_inv ..).symm

theorem impossible_reciprocal :
    ((enclosedInt 0).inv.valid) = false := by decide

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.reciprocal_range
#print axioms MHDFourCusp.MHD.General.SingleBump.impossible_reciprocal
