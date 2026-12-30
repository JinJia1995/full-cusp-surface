import MHDFourCusp.OrderAcousticDirection
import MHDFourCusp.GeneralTiming

/-!
# The spacelike margin for every assignment in the common time interval
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

theorem speed_bound (i : Family) : |i.c| < 5/3 := by
  rw [i.abs_c,Family.speed]
  rcases i.branch_cases with h|h <;> rw [h] <;> linarith only [root_bounds.2]

theorem speed_gap {i j : Family} (h : i.index < j.index) : 1 ≤ j.c-i.c := by
  cases i <;> cases j <;> norm_num [Family.index,Family.c,Family.sign,
    Family.speed,Family.branch] at h ⊢ <;> linarith only [Family.d_lower]

theorem Band.deviation {a : ℝ} (h : Band a) : |a-1| ≤ 1/20 := by
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem Band.drift {a : ℝ} (h : Band a) (i : Family) : |i.c*a-i.c| < 1/12 := by
  rw [← mul_sub_one,abs_mul]
  calc
    _ ≤ |i.c| * (1/20) := mul_le_mul_of_nonneg_left h.deviation (abs_nonneg _)
    _ < 1/12 := by linarith only [speed_bound i]

theorem separated {i j : Family} {a b : ℝ} (o : i.index < j.index)
    (ha : Band a) (hb : Band b) : 5/6 < j.c*b - i.c*a := by
  linarith only [(abs_lt.mp (ha.drift i)).2, (abs_lt.mp (hb.drift j)).1, speed_gap o]

theorem gap {i j : Family} {a b : ℝ} (h : i ≠ j) (ha : Band a) (hb : Band b) :
    2*|a-b| < |c 1 i*a - c 1 j*b| := by
  have e : |a-b| ≤ 1/10 := by
    rw [abs_le]
    constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]
  rw [c_one,c_one]
  rcases lt_or_gt_of_ne (Family.index_injective.ne h) with h'|h'
  · rw [abs_sub_comm (i.c*a)]
    exact lt_of_lt_of_le (by linarith only [e,separated h' ha hb]) (le_abs_self _)
  exact lt_of_lt_of_le (by linarith only [e,separated h' hb ha]) (le_abs_self _)

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.speed_bound
#print axioms MHDFourCusp.MHD.General.Prescribed.speed_gap
#print axioms MHDFourCusp.MHD.General.Prescribed.Band.deviation
#print axioms MHDFourCusp.MHD.General.Prescribed.Band.drift
#print axioms MHDFourCusp.MHD.General.Prescribed.separated
#print axioms MHDFourCusp.MHD.General.Prescribed.gap
