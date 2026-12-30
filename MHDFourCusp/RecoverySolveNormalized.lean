import MHDFourCusp.FullCoefficientsInterpolation
import MHDFourCusp.LowerMatrixUnits

/-! The normal inverse is measured in normalized residual variables.
Only its geometric input acquires a factor ε. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column
open PressureRows (Eigen)
open SmallFrozen

theorem P_scaleCoeff {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff) :
    (scaleCoeff ε c).P = c.P := by
  apply ContinuousLinearMap.ext
  intro v
  change v - (ε⁻¹*c.ℓ v) • ε • c.R = v - c.ℓ v • c.R
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ he, one_mul]

theorem normal_extension_scaleCoeff {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff) :
    Normal.extended (scaleCoeff ε c) = Normal.extended c := by
  unfold Normal.extended Normal.lift
  rw [P_scaleCoeff he]
  rfl

theorem sigmaH_scaleCoeff (ε : ℝ) (c : SmallFrozen.Coeff) (v : H) :
    Normal.sigmaH (scaleCoeff ε c) v = ε⁻¹ * Normal.sigmaH c v := by
  simp only [Normal.sigmaH,scaleCoeff,ContinuousLinearMap.smul_apply,smul_eq_mul,mul_neg]

theorem sigmaK_scaleCoeff {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff)
    (v : Fin 2 → ℝ) : Normal.sigmaK (scaleCoeff ε c) v = Normal.sigmaK c v := by
  simp only [Normal.sigmaK,scaleCoeff,Column.Coeff.C,ContinuousLinearMap.smul_apply,
    map_smul,smul_eq_mul]
  have eq : (∑ i, v i • ε • (c.D i + c.d i • ContinuousLinearMap.id ℝ State) c.V) =
      ε • (∑ i, v i • (c.D i + c.d i • ContinuousLinearMap.id ℝ State) c.V) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl (fun i _ => smul_comm (v i) ε _)
  rw [eq,map_smul,smul_eq_mul,inv_mul_cancel_left₀ he]

theorem slope_scaleCoeff (ε : ℝ) (c : SmallFrozen.Coeff) (v : Fin 2 → ℝ) :
    Normal.slope (scaleCoeff ε c) v = ε • Normal.slope c v := by
  unfold Normal.slope
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    change v i • ε • c.Ri i = ε • v i • c.Ri i
    exact smul_comm (v i) ε (c.Ri i)

theorem statePart_scaleCoeff {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff)
    (v : Normal.Tangent (Fin 2) State) :
    Normal.statePart (scaleCoeff ε c) v = Normal.statePart c v := by
  have hc (a : ℝ) (w : State) : (ε⁻¹ * a) • ε • w = a • w := by
    rw [smul_smul,mul_right_comm,inv_mul_cancel₀ he,one_mul]
  simp only [Normal.statePart,P_scaleCoeff he,sigmaH_scaleCoeff]
  simp only [scaleCoeff,Pi.smul_apply,hc]

theorem geometryPart_scaleCoeff {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff)
    (v : Fin 2 → Normal.Geometry (Fin 2)) :
    Normal.geometryPart (scaleCoeff ε c) v = ε • Normal.geometryPart c v := by
  have hC (j : Fin 2) : (scaleCoeff ε c).C j = c.C j := rfl
  simp only [Normal.geometryPart,P_scaleCoeff he,slope_scaleCoeff,hC,sigmaK_scaleCoeff he]
  simp only [scaleCoeff,Pi.smul_apply,map_smul, ← Finset.smul_sum]
  simp_rw [smul_comm (Normal.sigmaK c _) ε]
  rw [← Finset.smul_sum, smul_comm c.J ε, smul_add,smul_neg]

theorem solve_scaleCoeff_apply {ε : ℝ} (he : ε ≠ 0) (c : SmallFrozen.Coeff)
    (v : Input (Fin 2) State) :
    solve (scaleCoeff ε c) v = solve c (v.1, ε • v.2.1, v.2.2) := by
  rcases v with ⟨t,g,s⟩
  let L := Normal.extended c
  have hl := normal_extension_scaleCoeff he c
  have hp := P_scaleCoeff he c
  have hg : Normal.geometryMap (scaleCoeff ε c) L.toLinearMap g =
      ε • Normal.geometryMap c L.toLinearMap g := by
    apply Prod.ext
    · change L (Normal.geometryPart (scaleCoeff ε c) g) = ε • L (Normal.geometryPart c g)
      rw [geometryPart_scaleCoeff he,map_smul]
    · funext i
      change Normal.slope (scaleCoeff ε c) (g i).2 + (g i).1 • ε • c.V =
        ε • (Normal.slope c (g i).2 + (g i).1 • c.V)
      rw [slope_scaleCoeff,smul_add,smul_comm (g i).1 ε]
  have ht : Normal.stateMap (scaleCoeff ε c) L.toLinearMap t =
      Normal.stateMap c L.toLinearMap t := by
    apply Prod.ext
    · exact congrArg L (statePart_scaleCoeff he c t)
    · rfl
  unfold solve
  rw [hl,hp]
  change Normal.stateMap (scaleCoeff ε c) L.toLinearMap t +
    (Normal.geometryMap (scaleCoeff ε c) L.toLinearMap g + (L (c.P s.1),s.2)) =
      Normal.stateMap c L.toLinearMap t +
        (Normal.geometryMap c L.toLinearMap (ε • g) + (L (c.P s.1),s.2))
  rw [hg,ht,map_smul]

theorem solve_scaleCoeff_le {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 1) (c : SmallFrozen.Coeff) :
    ‖solve (scaleCoeff ε c)‖ ≤ ‖solve c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  rw [solve_scaleCoeff_apply he.ne']
  apply (ContinuousLinearMap.le_opNorm _ _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simp only [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos he]
  exact max_le_max le_rfl (max_le_max (mul_le_of_le_one_left (norm_nonneg _) hu) le_rfl)

end MHDFourCusp.MHD.PressureWord.Recovery

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.solve_scaleCoeff_le
