import MHDFourCusp.FieldRounding

/-!
# A certified twelve-degree exponential with outward rounding
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {x : ℝ}

theorem exp_error (hp : 0 ≤ x) (hq : x ≤ 1) :
    Real.exp x ≤ (∑ j ∈ Finset.range 13, x^j/(j.factorial : ℝ)) +
      2/((13:ℕ).factorial:ℝ) := by
  refine (Real.exp_bound' hp hq (n := 13) (by decide)).trans ?_
  apply add_le_add le_rfl
  have h : x^13 ≤ 1 := pow_le_one₀ hp hq
  norm_num [Nat.factorial]
  linarith only [h]

theorem Enclosure.segment (c : Enclosure x) (ok : c.valid = true)
    (hl : 0 ≤ c.lo) (hh : c.hi ≤ grid) : 0 ≤ x ∧ x ≤ 1 := by
  obtain ⟨l,r⟩ := c.sound ok
  have h : (0:ℝ) ≤ c.lo := by exact_mod_cast hl
  have e : (c.hi : ℝ) ≤ grid := by exact_mod_cast hh
  constructor <;> apply le_of_mul_le_mul_left _ grid_pos <;> linarith only [h,e,l,r]

def Enclosure.exp (c : Enclosure x) : Enclosure (Real.exp x) :=
  let v := c.taylor 13
  let u := v.add (twoBox.div (natBox (13:ℕ).factorial))
  ⟨v.lo,u.hi,c.valid && decide (0 ≤ c.lo) && decide (c.hi ≤ grid) && v.valid && u.valid,by
    intro ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨hx,hl⟩,hh⟩,hv⟩,hu⟩ := ok
    obtain ⟨hp,hq⟩ := c.segment hx hl hh
    exact ⟨(v.sound hv).1.trans
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hp 13) grid_pos.le),
      (mul_le_mul_of_nonneg_left (exp_error hp hq) grid_pos.le).trans (u.sound hu).2⟩⟩

/-- Six squarings suffice for the rescaling of the exponential. -/
def Enclosure.power64 (c : Enclosure x) : Enclosure (x^64) :=
  c.sq.sq.sq.sq.sq.sq.change (by rw [← pow_mul,← pow_mul,← pow_mul,← pow_mul,← pow_mul])

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.exp_error
#print axioms MHDFourCusp.MHD.General.SingleBump.Enclosure.segment
