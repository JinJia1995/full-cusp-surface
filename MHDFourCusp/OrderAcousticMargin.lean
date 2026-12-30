import MHDFourCusp.OrderAcousticRow

/-!
# Separating the four row values with a common pressure or velocity
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- The slot held fixed as the four target times vary. -/
inductive Fixed
  | pressure
  | velocity

def Fixed.dp : Fixed → ℝ
  | .pressure => 0
  | .velocity => 1

def Fixed.dv : Fixed → ℝ
  | .pressure => 1
  | .velocity => 0

def normalizer (i : Family) : ℝ := row i i.sign i.branch

def axis (b : Fixed) (i : Family) : ℝ := row i b.dp b.dv

theorem root_bounds : 223/100 < Family.d ∧ Family.d < 224/100 := by
  constructor <;> nlinarith [Family.d_sq,Family.d_lower]

theorem axis_bounds (b : Fixed) (i : Family) :
    18/100 < |axis b i| ∧ |axis b i| < 54/100 := by
  have hd := root_bounds
  cases b
  · rw [axis,row,Fixed.dp,Fixed.dv,mul_zero,zero_add,mul_one,
      abs_of_pos (mul_pos (weight_pos i) i.speed_pos),weight,Family.speed]
    rcases i.branch_cases with h|h <;> rw [h] <;> constructor <;>
      linarith only [hd.1,hd.2,Family.d_sq]
  · rw [axis,row,Fixed.dp,Fixed.dv,mul_zero,add_zero,mul_one,abs_mul,
      abs_of_pos (weight_pos i)]
    have hs : |i.sign| = 1 := by rcases i.sign_cases with h|h <;> simp [h]
    rw [hs,mul_one,weight]
    rcases i.branch_cases with h|h <;> rw [h] <;> constructor <;> linarith only [hd.1,hd.2]

theorem normalizer_pos (i : Family) : 0 < normalizer i := by
  rw [normalizer,row,← sq,i.sign_sq]
  apply mul_pos (weight_pos i)
  rcases i.branch_cases with h|h <;> rw [Family.speed,h] <;> linarith [root_bounds.1,root_bounds.2]

theorem other_margin {i j : Family} (h : i ≠ j) :
    -9 < row j i.sign i.branch / normalizer i ∧
    row j i.sign i.branch / normalizer i < 2/3 := by
  rw [lt_div_iff₀ (normalizer_pos i),div_lt_iff₀ (normalizer_pos i)]
  have hd := root_bounds
  cases i <;> cases j <;> first | contradiction | skip
  all_goals
    norm_num [normalizer,row,weight,Family.sign,Family.speed,Family.branch]
    constructor <;> linarith only [Family.d_sq,hd.1,hd.2]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.root_bounds
#print axioms MHDFourCusp.MHD.General.Prescribed.axis_bounds
#print axioms MHDFourCusp.MHD.General.Prescribed.normalizer_pos
#print axioms MHDFourCusp.MHD.General.Prescribed.other_margin
