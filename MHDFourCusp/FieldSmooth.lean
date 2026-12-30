import MHDFourCusp.FieldInteraction
import MHDFourCusp.FieldCorrection

/-!
# Smooth dependence of the fixed-profile coefficients on the field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {f : ℝ → ℝ} {φ : ℝ → State} {V : ℝ → ℝ} {q : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields)
include hf hb

theorem B_parameter (φ : ℝ → State) (i : Family) (a : ℝ) :
    ContDiff ℝ ∞ fun x => B (f x) φ i a := by
  unfold B
  apply ContDiff.neg
  apply ContDiff.sum
  intro j hj
  have e := (Finset.mem_erase.mp hj).1.symm
  have score := rest_parameter hf hb (PlaneEquations.speedDerivative_smooth i j)
  have gap (x) : c (f x) i - c (f x) j ≠ 0 :=
    abs_pos.mp (lt_trans (by norm_num) (characteristic_gap e (background_mem (hb x))))
  have hp := (rest_parameter hf hb (magnetosonicRow_smooth j)).clm_apply
    (contDiff_const (c := φ a))
  exact (score.div ((speed_parameter hf hb i).sub (speed_parameter hf hb j)) gap).mul hp

theorem Q_parameter (h : PlaneProfile φ) (i : Family) (a : ℝ) :
    ContDiff ℝ ∞ fun x => Q (f x) φ i a := by
  have hg : ∀ {U}, U ∈ oblique → ContDiffAt ℝ ∞ (genuine i) U :=
    PlaneEquations.speedDerivative_smooth i i
  have dg := rest_parameter hf hb (H := fderiv ℝ (genuine i))
    (fun hu => (hg hu).fderiv_right (m := ∞) (by simp))
  have hr := rest_parameter hf hb (magnetosonicRow_smooth i)
  unfold Q
  simp_rw [projection_deriv h]
  exact ((rest_parameter hf hb hg).mul (V₂_parameter hf hb h i a)).add
    (((dg.clm_apply (rest_parameter hf hb (column_smooth i))).mul
      (hr.clm_apply contDiff_const)).mul (hr.clm_apply contDiff_const))

theorem weight_parameter (i : Family) : ContDiff ℝ ∞ fun x => weight (f x) i := by
  have hg : ∀ {U}, U ∈ oblique → ContDiffAt ℝ ∞ (genuine i) U :=
    PlaneEquations.speedDerivative_smooth i i
  have hw : ContDiff ℝ ∞ fun x => w (f x) i :=
    ((speed_parameter hf hb i).pow 2).sub contDiff_const
  have eq (x) : weight (f x) i =
      i.sign * (genuine i (background (f x))/(2*(1+w (f x) i^2))) := by
    rw [genuine_weight (hb x)]
    rcases i.sign_cases with e|e <;> rw [e] <;> ring
  simp_rw [eq]
  exact contDiff_const.mul ((rest_parameter hf hb hg).div
    (contDiff_const.mul (contDiff_const.add (hw.pow 2))) (fun x => by positivity))

theorem shift_parameter (h : Shape V q) (i : Family) :
    ContDiff ℝ ∞ fun x => shift (f x) V q i := by
  have ht : ContDiff ℝ ∞ fun x => 1/(strength V q*weight (f x) i) :=
    contDiff_const.div (contDiff_const.mul (weight_parameter hf hb i))
      (fun x => (mul_pos h.amplitude (weight_pos (hb x) i)).ne')
  exact (ht.mul (B_parameter hf hb (pulse V) i (label q i))).add
    ((ht.pow 2).mul (Q_parameter hf hb h.plane i (label q i)))

omit hf hb in
theorem shift_smooth (h : Shape V q) (i : Family) :
    ContDiffAt ℝ ∞ (fun x => shift x V q i) b₀ := by
  obtain ⟨g,hg,mem,eq⟩ := critical_coordinate
  apply (shift_parameter hg mem h i).contDiffAt.congr_of_eventuallyEq
  filter_upwards [eq] with x hx
  rw [hx,id_eq]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.B_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.Q_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.weight_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_parameter
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_smooth
