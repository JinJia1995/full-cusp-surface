import MHDFourCusp.PressureGerm

/-! A fixed physical line through the pressure event. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Chart
open Divergence (Point)

def atLong (z : Point) (x : ℝ) : Point := z+(x-label z) • db

theorem atLong_label (z : Point) (x : ℝ) : label (atLong z x) = x := by
  unfold atLong
  rw [map_add,map_smul,label_b,smul_eq_mul,mul_one,add_sub_cancel]

end MHDFourCusp.MHD.PressureRows.Chart
end
#print axioms MHDFourCusp.MHD.PressureRows.Chart.atLong_label
