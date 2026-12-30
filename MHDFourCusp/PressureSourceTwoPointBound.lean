import MHDFourCusp.PressureSourceTwoPoint

/-! With the two fixed samples estimated separately, only the normal
column is multiplied by an inverse power of the amplitude. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.CoreProjection
open Cusp
open PressureRows (Eigen Chart)

theorem source_two_point_bound {e : Eigen} {q : Chart} {x : Point}
    {ε w C K T U : ℝ} (he : 0 < ε) (hε : ε ≤ 1)
    (hq : Smooth q x) (hqε : q.e = e.scaled ε) (α : Word)
    (hw : 0 ≤ w) (hC : 0 ≤ C) (hK : 0 ≤ K) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (h₁ : w * ‖error α (projectedOp (e.scaled 1))
      (projectedForceAt (e.scaled 1)) (state q) x‖ ≤ C*(T+U))
    (h₂ : w * ‖error α (projectedOp (e.scaled 2))
      (projectedForceAt (e.scaled 2)) (state q) x‖ ≤ C*(T+U))
    (hB : ε⁻¹ * (w * ‖terms 1 α (badOp e ∘ state q) (gradient (state q)) x‖) ≤ K*T) :
    w * ‖((source q α x).v, (source q α x).compat)‖ ≤ (3*C+K)*(T+U) := by
  let F₁ := error α (projectedOp (e.scaled 1)) (projectedForceAt (e.scaled 1)) (state q) x
  let F₂ := error α (projectedOp (e.scaled 2)) (projectedForceAt (e.scaled 2)) (state q) x
  let D := terms 1 α (badOp e ∘ state q) (gradient (state q)) x
  let a := 2-ε
  let b := ε-1
  let d := poleCoeff ε
  have hd := poleCoeff_bounds he hε
  have ha : 0 ≤ a := by unfold a; linarith only [hε]
  have hb : b ≤ 0 := sub_nonpos.mpr hε
  have hab : |a| + |b| ≤ 3 := by
    rw [abs_of_nonneg ha, abs_of_nonpos hb]
    unfold a b
    linarith only [he]
  rw [source_two_point he.ne' hq hqε α]
  change w * ‖a • F₁ + b • F₂ - d • D‖ ≤ _
  calc
    _ ≤ w * (‖a • F₁‖ + ‖b • F₂‖ + ‖d • D‖) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add_right (norm_add_le _ _) _)) hw
    _ = |a| * (w*‖F₁‖) + |b| * (w*‖F₂‖) + d*(w*‖D‖) := by
      have hd' : 0 ≤ d := hd.1
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hd']
      ring
    _ ≤ |a| * (C*(T+U)) + |b| * (C*(T+U)) + K*T :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg a))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg b)))
        ((mul_le_mul_of_nonneg_right hd.2 (mul_nonneg hw (norm_nonneg D))).trans hB)
    _ = (|a|+|b|)*(C*(T+U)) + K*T := by ring
    _ ≤ 3*(C*(T+U)) + K*(T+U) :=
      add_le_add (mul_le_mul_of_nonneg_right hab (mul_nonneg hC (add_nonneg hT hU)))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hU) hK)
    _ = (3*C+K)*(T+U) := by ring

end MHDFourCusp.MHD.PressureWord.CoreProjection

#print axioms MHDFourCusp.MHD.PressureWord.CoreProjection.source_two_point_bound
