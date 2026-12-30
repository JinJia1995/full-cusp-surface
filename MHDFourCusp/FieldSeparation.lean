import MHDFourCusp.FieldTimes
import MHDFourCusp.FieldRatio

/-!
# Separation of the four leading positions after division by the fast time
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b q : ℝ} {i j : Family} {V : ℝ → ℝ}

/-- Normalize the times by the fast time. -/
def scaled (b : ℝ) (i : Family) := if i.branch = 1 then 1 else ratio b

theorem Shape.scaled_time (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    arrival b (pulse V) i = scaled b i * (1/(strength V q*Hf b)) := by
  have hm := h.amplitude
  have hf := Hf_pos hb
  have hs := Hs_pos hb
  rcases i.branch_cases with he|he
  · rw [h.fast_time hb he,scaled,if_pos he,one_mul]
  · rw [h.slow_time hb he,scaled,if_neg (by rw [he]; norm_num),ratio]
    field_simp
    ring

theorem time_gap (hb : b ∈ fields) (i j : Family) :
    |scaled b i - scaled b j| < 11/100 := by
  obtain ⟨lo,hi⟩ := ratio_bounds hb
  rw [abs_lt,scaled,scaled]
  split_ifs <;> constructor <;> linarith only [lo,hi]

theorem position_gap (hb : b ∈ fields) (hij : i.index < j.index) :
    91/100 < c b j * scaled b j - c b i * scaled b i := by
  have hf (u : Family) (hu : u.branch = 1) : c b u * scaled b u = u.sign * fast b := by
    rw [fast_c hb hu,scaled,if_pos hu,mul_one]
  have hs (u : Family) (hu : u.branch = -1) : c b u * scaled b u =
      u.sign * (slow b * ratio b) := by
    rw [slow_c hb hu,scaled,if_neg (by rw [hu]; norm_num),mul_assoc]
  obtain ⟨h₁,h₂⟩ := ratio_space hb
  cases i <;> cases j <;> norm_num [Family.index] at hij
  all_goals
    simp only [hf .leftFast rfl,hf .rightFast rfl,hs .leftSlow rfl,hs .rightSlow rfl,
      Family.sign]
    linarith only [h₁,h₂]

theorem Shape.separated (h : Shape V q) (hb : b ∈ fields) (i j : Family) (hne : i ≠ j) :
    2*|arrival b (pulse V) i - arrival b (pulse V) j| <
      |c b i * arrival b (pulse V) i - c b j * arrival b (pulse V) j| := by
  have hp : 91/100 < |c b i*scaled b i-c b j*scaled b j| := by
    rcases lt_or_gt_of_ne (Family.index_injective.ne hne) with hij|hji
    · rw [abs_sub_comm]
      exact lt_of_lt_of_le (position_gap hb hij) (le_abs_self _)
    · exact lt_of_lt_of_le (position_gap hb hji) (le_abs_self _)
  have pos := one_div_pos.mpr (mul_pos h.amplitude (Hf_pos hb))
  rw [h.scaled_time hb i,h.scaled_time hb j,← mul_assoc,← mul_assoc,
    ← sub_mul,← sub_mul,abs_mul,abs_mul,← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith only [time_gap hb i j,hp]) (abs_pos.mpr pos.ne')

theorem Shape.initial (h : Shape V q) (hb : b ∈ fields) :
    InitialTest (background b) (pulse V) (label q) (arrival b (pulse V)) :=
  test hb h.plane (h.positive hb) (h.minimizer hb) (h.curvature hb) (h.separated hb)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.scaled_time
#print axioms MHDFourCusp.MHD.General.SingleBump.time_gap
#print axioms MHDFourCusp.MHD.General.SingleBump.position_gap
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.separated
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.initial
