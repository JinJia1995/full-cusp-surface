import FriedrichsPicardFixed
import Mathlib.Analysis.NormedSpace.OperatorNorm.Basic

namespace Cusp.LocalConstruction
open Set
open scoped NNReal
noncomputable section

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Radial retraction onto the norm ball. Only Lipschitz continuity is
needed; we never differentiate this map. -/
def radialRetraction (R : ℝ) (x : Y) : Y := (R / max R ‖x‖) • x

theorem radialRetraction_mem (R : ℝ) (hR : 0 < R) (x : Y) :
    radialRetraction R x ∈ Metric.closedBall 0 R := by
  rw [Metric.mem_closedBall, dist_zero_right, radialRetraction, norm_smul,
    Real.norm_of_nonneg (div_nonneg hR.le (le_max_left _ _ |>.trans' hR.le))]
  calc
    _ ≤ (R / max R ‖x‖) * max R ‖x‖ := mul_le_mul_of_nonneg_left (le_max_right _ _)
      (div_nonneg hR.le (hR.le.trans (le_max_left _ _)))
    _ = R := div_mul_cancel₀ _ (hR.trans_le (le_max_left _ _)).ne'

theorem radialRetraction_eq (R : ℝ) (hR : 0 < R) {x : Y} (hx : ‖x‖ ≤ R) :
    radialRetraction R x = x := by
  rw [radialRetraction, max_eq_left hx, div_self hR.ne', one_smul]

theorem radialRetraction_lipschitz (R : ℝ) (hR : 0 < R) :
    LipschitzWith 2 (radialRetraction (Y := Y) R) := by
  apply lipschitzWith_iff_norm_sub_le.mpr
  have horder (x y : Y) (hxy : ‖x‖ ≤ ‖y‖) :
      ‖radialRetraction R x - radialRetraction R y‖ ≤ 2 * ‖x-y‖ := by
    let a := max R ‖x‖
    let b := max R ‖y‖
    have ha : 0 < a := hR.trans_le (le_max_left _ _)
    have hb : 0 < b := hR.trans_le (le_max_left _ _)
    have hab : a ≤ b := max_le_max le_rfl hxy
    have hba : b-a ≤ ‖x-y‖ := by
      have h₁ : R ≤ a + ‖x-y‖ := (le_max_left R ‖x‖).trans (le_add_of_nonneg_right (norm_nonneg _))
      have h₂ : ‖y‖ ≤ a + ‖x-y‖ := by
        have h := norm_sub_norm_le y x
        rw [norm_sub_rev] at h
        have hx : ‖x‖ ≤ a := le_max_right _ _
        linarith
      exact sub_le_iff_le_add.mpr (by rw [add_comm]; exact max_le h₁ h₂)
    have hRb : R / b ≤ 1 := (div_le_iff₀ hb).mpr (by rw [one_mul]; exact (show R ≤ b from le_max_left R ‖y‖))
    have hRab : 0 ≤ R / a - R / b := sub_nonneg.mpr
      (div_le_div_of_nonneg_left hR.le ha hab)
    have hx : ‖x‖ ≤ a := le_max_right _ _
    have he : (R / a - R / b) * a = (R / b) * (b-a) := by
      field_simp [ha.ne', hb.ne']
      ring
    change ‖(R/a) • x - (R/b) • y‖ ≤ _
    have hs : (R/a) • x - (R/b) • y = (R/b) • (x-y) + (R/a-R/b) • x := by
      rw [smul_sub, sub_smul]
      abel
    rw [hs]
    calc
      _ ≤ ‖(R/b) • (x-y)‖ + ‖(R/a-R/b) • x‖ := norm_add_le _ _
      _ = (R/b) * ‖x-y‖ + (R/a-R/b) * ‖x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hb.le),
          Real.norm_of_nonneg hRab]
      _ ≤ ‖x-y‖ + (R/a-R/b) * a :=
        add_le_add (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hRb (norm_nonneg (x-y))) (mul_le_mul_of_nonneg_left hx hRab)
      _ = ‖x-y‖ + (R/b) * (b-a) := by rw [he]
      _ ≤ ‖x-y‖ + ‖x-y‖ := add_le_add_left
        ((mul_le_mul_of_nonneg_left hba (div_nonneg hR.le hb.le)).trans
         (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hRb (norm_nonneg (x-y)))) _
      _ = _ := by ring
  intro x y
  change _ ≤ 2 * _
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact horder x y h
  · simpa only [norm_sub_rev y x, norm_sub_rev (radialRetraction R y) (radialRetraction R x)]
      using horder y x h

/-- A bounded, ball-Lipschitz vector field admits a clipped trajectory
on any prescribed finite interval. On the open set where it stays in
the clipping ball this is the original ODE. -/
theorem clipped_flow_on_any_window [CompleteSpace Y]
    (F : Y → Y) (u₀ : Y) {R T C : ℝ} (hR : 0 < R) (hT : 0 < T) (hC : 0 ≤ C)
    {K : ℝ≥0} (hLip : LipschitzOnWith K F (Metric.closedBall (0 : Y) R))
    (hBd : ∀ v ∈ Metric.closedBall (0 : Y) R, ‖F v‖ ≤ C) :
    ∃ U : ℝ → Y, U 0 = u₀ ∧ ContinuousOn U (Ioo (-T) T) ∧
      ∀ t ∈ Ioo (-T) T, ‖U t‖ ≤ R → HasDerivAt U (F (U t)) t := by
  let G := F ∘ radialRetraction (Y := Y) R
  have hG : LipschitzWith (K*2) G := by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have h₁ := lipschitzOnWith_iff_norm_sub_le.mp hLip
      (radialRetraction_mem R hR x) (radialRetraction_mem R hR y)
    have h₂ := lipschitzWith_iff_norm_sub_le.mp (radialRetraction_lipschitz (Y := Y) R hR) x y
    exact h₁.trans (by simpa only [NNReal.coe_mul, mul_assoc] using mul_le_mul_of_nonneg_left h₂ K.2)
  have hbound v : ‖G v‖ ≤ C := hBd _ (radialRetraction_mem R hR v)
  have hP : IsPicardLindelof (fun _ : ℝ => G) (-T) 0 T u₀ (K*2) (C*T) C := by
    refine ⟨⟨by linarith, hT.le⟩, mul_nonneg hC hT.le, (fun _ _ => hG.lipschitzOnWith),
      (fun _ _ => continuousOn_const), (fun _ _ v _ => hbound v), ?_⟩
    simp
  obtain ⟨U,hU,hode⟩ := hP.exists_forall_hasDerivWithinAt_Icc_eq u₀
  have hd t (ht : t ∈ Ioo (-T) T) : HasDerivAt U (G (U t)) t :=
    (hode t ⟨ht.1.le,ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  exact ⟨U,hU,(fun t ht => (hd t ht).continuousAt.continuousWithinAt),fun t ht h =>
    by simpa only [G, Function.comp_apply, radialRetraction_eq R hR h] using hd t ht⟩

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.clipped_flow_on_any_window
