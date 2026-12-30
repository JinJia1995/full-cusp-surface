import MHDFourCusp.OrderAcousticMargin

/-!
# Adjusting one component for each prescribed inverse compression time
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- The four time coefficients may be chosen independently in this interval. -/
def Band (a : ℝ) : Prop := 19/20 ≤ a ∧ a ≤ 21/20

theorem Band.pos {a : ℝ} (h : Band a) : 0 < a := lt_of_lt_of_le (by norm_num) h.1

theorem Band.reciprocal {a : ℝ} (h : Band a) :
    5/6 < 1/a ∧ |1/a-1| ≤ 1/19 := by
  rw [abs_le,le_sub_iff_add_le,sub_le_iff_le_add,lt_div_iff₀ h.pos,le_div_iff₀ h.pos,
    div_le_iff₀ h.pos]
  constructor
  · linarith only [h.2]
  constructor <;> linarith only [h.1,h.2]

theorem axis_ne (b : Fixed) (i : Family) : axis b i ≠ 0 :=
  abs_pos.mp (lt_trans (by norm_num) (axis_bounds b i).1)

def pressure (b : Fixed) (i : Family) (a : ℝ) : ℝ :=
  i.sign / normalizer i + (1/a-1) * b.dp / axis b i

def velocity (b : Fixed) (i : Family) (a : ℝ) : ℝ :=
  i.branch / normalizer i + (1/a-1) * b.dv / axis b i

def response (b : Fixed) (i j : Family) (a : ℝ) :=
  row j (pressure b i a) (velocity b i a)

theorem response_eq (b : Fixed) (i j : Family) (a : ℝ) :
    response b i j a = row j i.sign i.branch / normalizer i +
      (1/a-1) * (axis b j / axis b i) := by
  unfold response pressure velocity
  rw [show axis b j = row j b.dp b.dv from rfl]
  unfold row
  ring

theorem response_self (b : Fixed) (i : Family) (a : ℝ) :
    response b i i a = 1/a := by
  rw [response_eq,show row i i.sign i.branch = normalizer i from rfl,div_self (normalizer_pos i).ne',div_self (axis_ne b i)]
  ring

theorem response_other {i j : Family} {a : ℝ} (b : Fixed) (h : i ≠ j) (ha : Band a) :
    -10 < response b i j a ∧ response b i j a < 5/6 := by
  have hr : |axis b j / axis b i| < 3 := by
    rw [abs_div,div_lt_iff₀ (abs_pos.mpr (axis_ne b i))]
    linarith only [(axis_bounds b i).1,(axis_bounds b j).2]
  have small : |(1/a-1) * (axis b j / axis b i)| < 1/6 := by
    rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_mul ha.reciprocal.2 hr.le (abs_nonneg _) (by norm_num))
      (by norm_num)
  rw [response_eq]
  obtain ⟨lo,hi⟩ := abs_lt.mp small
  obtain ⟨l,u⟩ := other_margin h
  constructor <;> linarith only [lo,hi,l,u]

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.Band.pos
#print axioms MHDFourCusp.MHD.General.Prescribed.Band.reciprocal
#print axioms MHDFourCusp.MHD.General.Prescribed.axis_ne
#print axioms MHDFourCusp.MHD.General.Prescribed.response_eq
#print axioms MHDFourCusp.MHD.General.Prescribed.response_self
#print axioms MHDFourCusp.MHD.General.Prescribed.response_other
