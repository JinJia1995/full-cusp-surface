import MHDFourCusp.FieldExponential

/-!
# Values and slopes of the explicit pressure bump
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

def heightSlope (x : ℝ) := -deriv Bump.ψ x

theorem bump_power {x : ℝ} (h : 0 < 1-x^2) :
    Bump.ψ x = (Real.exp (1/(64*(1-x^2))))⁻¹ ^ 64 := by
  have e : |x| < 1 := by nlinarith only [sq_abs x,h]
  rw [Bump.inside e,← Real.exp_neg,← Real.exp_nat_mul]
  congr 1
  push_cast
  field_simp

theorem heightSlope_eq (x : ℝ) :
    heightSlope x = 2*x/(1-x^2)^2 * Bump.ψ x := by
  rw [heightSlope,Bump.slope_eq]
  ring

def Enclosure.bump {x : ℝ} (c : Enclosure x) : Enclosure (Bump.ψ x) :=
  let a := oneBox.sub c.sq
  let n : Enclosure (64:ℝ) := (natBox 64).change (by norm_num)
  let v := (oneBox.div (n.mul a)).exp.inv.power64
  ⟨v.lo,v.hi,a.valid && decide (0 < a.lo) && v.valid,by
    intro ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    have l : (0:ℝ) < a.lo := by exact_mod_cast ok.1.2
    have h : 0 < 1-x^2 := pos_of_mul_pos_right (l.trans_le (a.sound ok.1.1).1) grid_pos.le
    rw [bump_power h]
    exact v.sound ok.2⟩

def Enclosure.slopeBox {x : ℝ} (c : Enclosure x) : Enclosure (heightSlope x) :=
  (((twoBox.mul c).div (oneBox.sub c.sq).sq).mul c.bump).change (heightSlope_eq x).symm

theorem q_tight :
    759835685651/1000000000000 < Bump.q ∧ Bump.q < 759835685652/1000000000000 := by
  constructor
  · apply lt_of_pow_lt_pow_left₀ 4 Bump.q_pos.le
    rw [Bump.q_fourth]; norm_num
  · apply lt_of_pow_lt_pow_left₀ 4 (by norm_num)
    rw [Bump.q_fourth]; norm_num

def qBox : Enclosure Bump.q :=
  ⟨759835685651,759835685652,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [q_tight.1,q_tight.2]⟩

theorem bump_evaluation :
    qBox.bump.test 93850000000 93860000000 = true ∧
    qBox.slopeBox.test 798420000000 798440000000 = true := by
  decide +kernel

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.bump_power
#print axioms MHDFourCusp.MHD.General.SingleBump.heightSlope_eq
#print axioms MHDFourCusp.MHD.General.SingleBump.q_tight
#print axioms MHDFourCusp.MHD.General.SingleBump.bump_evaluation
