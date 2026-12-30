import MHDFourCusp.FieldRays

/-!
# Uniform field derivatives of the two time corrections
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {I : Type*} [TopologicalSpace I] {f : ℝ → ℝ}
    {φ : I → ℝ → State} {a : I → ℝ} {D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ z, f z ∈ fields)
    (h : ∀ s, PlaneProfile (φ s)) (hj : LabelJets φ) (ha : Continuous a)
include hf hb hj ha

theorem spacing_jets (i : Family) :
    LabelJets (fun s x => B (f x) (φ s) i (a s)) := by
  unfold B
  apply LabelJets.neg
  apply LabelJets.sum
  intro j hj'
  have e := (Finset.mem_erase.mp hj').1.symm
  have score := rest_parameter hf hb (PlaneEquations.speedDerivative_smooth i j)
  have gap (x) : c (f x) i - c (f x) j ≠ 0 :=
    abs_pos.mp (lt_trans (by norm_num) (characteristic_gap e (background_mem (hb x))))
  have ratio := score.div ((speed_parameter hf hb i).sub (speed_parameter hf hb j)) gap
  exact (fixed ratio).mul
    ((fixed (rest_parameter hf hb (magnetosonicRow_smooth j))).clm_apply
      (LabelJets.const (hj.joint.comp (continuous_id.prodMk ha))))

include h in
theorem correction_jets (hd : 0 ≤ D)
    (hs : ∀ s y, D < |y| → φ s y = 0) (i : Family) :
    LabelJets (fun s x => Q (f x) (φ s) i (a s)) := by
  have hg : ∀ {U}, U ∈ oblique → ContDiffAt ℝ ∞ (genuine i) U :=
    PlaneEquations.speedDerivative_smooth i i
  have dg := rest_parameter hf hb (H := fderiv ℝ (genuine i))
    (fun hu => (hg hu).fderiv_right (m := ∞) (by simp))
  have hr := rest_parameter hf hb (magnetosonicRow_smooth i)
  have p := continuous_id.prodMk ha
  unfold Q
  simp_rw [projection_deriv (h _)]
  exact ((fixed (rest_parameter hf hb hg)).mul
    (interaction_jets hf hb h hj ha hd hs i)).add
    (((fixed (dg.clm_apply (rest_parameter hf hb (column_smooth i)))).mul
      ((fixed hr).clm_apply (LabelJets.const (hj.joint.comp p)))).mul
      ((fixed hr).clm_apply (LabelJets.const (hj.slope.joint.comp p))))

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.spacing_jets
#print axioms MHDFourCusp.MHD.General.SingleBump.correction_jets
