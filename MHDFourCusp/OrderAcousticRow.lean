import MHDFourCusp.GeneralProfile
import MHDFourCusp.Projection

/-!
# Pressure and longitudinal velocity in the magnetosonic rows
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

/-- Pure pressure and longitudinal velocity perturbations in the full state. -/
def acoustic (P V : ℝ) : State :=
  primitive P (fun j => if j = 0 then V else 0) (fun _ => 0) 0

theorem row_acoustic (i : Family) (P V : ℝ) :
    magnetosonicRow i rest (acoustic P V) = (P + i.c * V) / (2 * (1+i.c^2)) := by
  rw [magnetosonicRow_apply, column_norm, metric_blocks, Fin.sum_univ_succ,
    Fin.sum_univ_succ]
  norm_num [acoustic, Fin.sum_univ_two, gamma]

/-- The two positive scalar factors in the two-component test. -/
def weight (i : Family) : ℝ := (17 * Family.d + i.branch) / 120

def row (i : Family) (P V : ℝ) : ℝ := weight i * (i.sign * P + i.speed * V)

theorem weight_pos (i : Family) : 0 < weight i := by
  unfold weight
  rcases i.branch_cases with h|h <;> rw [h] <;> linarith [Family.d_lower]

theorem genuine_weight (i : Family) : i.G = weight i * (2*(1+i.c^2)) := by
  rw [weight, Family.G, i.c_sq, Family.speed]
  have hd : 0 < Family.d := by linarith [Family.d_lower]
  have eq : Family.d ^ 3 = 5 * Family.d := by rw [pow_succ,Family.d_sq]
  rcases i.branch_cases with h|h <;> rw [h] <;> field_simp <;>
    linarith only [Family.d_sq,eq]

theorem actual_row (i : Family) (P V : ℝ) :
    genuine i (background 1) * magnetosonicRow i (background 1) (acoustic P V) =
      row i P V := by
  rw [background_one, genuine_rest, row_acoustic, genuine_weight, row]
  have hd : 0 < 2*(1+i.c^2) := by positivity
  field_simp
  rw [Family.c]
  rcases i.sign_cases with h|h <;> rw [h] <;> ring

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.row_acoustic
#print axioms MHDFourCusp.MHD.General.Prescribed.weight_pos
#print axioms MHDFourCusp.MHD.General.Prescribed.genuine_weight
#print axioms MHDFourCusp.MHD.General.Prescribed.actual_row
