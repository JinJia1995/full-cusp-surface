import MHDFourCusp.RecoveryRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery
open Cusp Column
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- In the actual normal recovery, the residual state and sources
already have physical units. Only the geometry input obtains ε. -/
theorem recover_normal_units (c : Coeff ι E) (ε : ℝ) (he : ε ≠ 0)
    (v : Normal.Tangent ι E)
    (k : ι → Normal.Geometry ι)
    (s : Normal.State ι E) :
    solve ({ c with R := ε • c.R, Ri := ε • c.Ri, V := ε • c.V, ℓ := ε⁻¹ • c.ℓ }) (v,k,s) = solve c (v,ε • k,s) := by
  let d : Coeff ι E := { c with R := ε • c.R, Ri := ε • c.Ri, V := ε • c.V, ℓ := ε⁻¹ • c.ℓ }
  have hP : d.P = c.P := by
    apply ContinuousLinearMap.ext
    intro w
    change w - ((ε⁻¹ • c.ℓ) w) • (ε • c.R) = w - c.ℓ w • c.R
    rw [ContinuousLinearMap.smul_apply]
    simp only [smul_eq_mul,smul_smul]
    have hh : (ε⁻¹ * c.ℓ w) * ε = c.ℓ w := by field_simp [he]
    rw [hh]
  have hLift : Normal.lift d = Normal.lift c := by
    apply ContinuousLinearMap.ext
    intro w
    rw [Normal.lift_apply,Normal.lift_apply,hP]
  have hExt : Normal.extended d = Normal.extended c := by
    unfold Normal.extended
    rw [hLift,hP]
  have hSlope (u : ι → ℝ) : Normal.slope d u = ε • Normal.slope c u := by
    unfold Normal.slope
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact smul_comm _ _ _
  have hH (u : Normal.State ι E) : Normal.sigmaH d u = ε⁻¹ * Normal.sigmaH c u := by
    unfold Normal.sigmaH
    change -((ε⁻¹ • c.ℓ) _) = _
    simp only [ContinuousLinearMap.smul_apply,smul_eq_mul,mul_neg] <;> rfl
  have hK (u : ι → ℝ) : Normal.sigmaK d u = Normal.sigmaK c u := by
    have hh : (∑ j, u j • d.C j d.V) = ε • (∑ j, u j • c.C j c.V) := by
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change u j • c.C j (ε • c.V) = ε • (u j • c.C j c.V)
      rw [map_smul,smul_comm]
    unfold Normal.sigmaK
    rw [hh]
    change (ε⁻¹ • c.ℓ) _ = _
    rw [ContinuousLinearMap.smul_apply,map_smul,smul_smul,inv_mul_cancel₀ he,one_smul]
  have hState : Normal.statePart d v = Normal.statePart c v := by
    unfold Normal.statePart
    change -v.1.1 - (∑ i, d.P (c.D i (v.2 i).1)) +
      (∑ i, Normal.sigmaH d (v.2 i) • (ε • c.Ri i)) = _
    rw [hP]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [hH,smul_smul]
    have hh : (ε⁻¹ * Normal.sigmaH c (v.2 i)) * ε = Normal.sigmaH c (v.2 i) := by field_simp [he]
    rw [hh]
  have hGeom : Normal.geometryPart d k = ε • Normal.geometryPart c k := by
    unfold Normal.geometryPart
    change -(∑ i, d.P (c.C i (Normal.slope d (k i).2))) +
      c.J • (∑ i, Normal.sigmaK d (k i).2 • (ε • c.Ri i)) = _
    simp only [hP,hSlope,hK,map_smul]
    have hh (i : ι) : Normal.sigmaK c (k i).2 • (ε • c.Ri i) =
        ε • (Normal.sigmaK c (k i).2 • c.Ri i) := smul_comm _ _ _
    rw [show (∑ i, Normal.sigmaK c (k i).2 • (ε • c.Ri i)) =
      ∑ i, ε • (Normal.sigmaK c (k i).2 • c.Ri i) by
        exact Finset.sum_congr rfl (fun i _ => hh i)]
    rw [← Finset.smul_sum,← Finset.smul_sum,smul_add,smul_neg,smul_comm c.J ε]
  change Normal.stateMap d (Normal.extended d).toLinearMap v +
      (Normal.geometryMap d (Normal.extended d).toLinearMap k + ((Normal.extended d) (d.P s.1),s.2)) =
    Normal.stateMap c (Normal.extended c).toLinearMap v +
      (Normal.geometryMap c (Normal.extended c).toLinearMap (ε • k) + ((Normal.extended c) (c.P s.1),s.2))
  rw [hExt,hP,map_smul]
  have hv : Normal.stateMap d (Normal.extended c).toLinearMap v =
      Normal.stateMap c (Normal.extended c).toLinearMap v := by
    change ((Normal.extended c) (Normal.statePart d v),_) =
      ((Normal.extended c) (Normal.statePart c v),_)
    rw [hState]
  rw [hv]
  congr 1
  congr 1
  apply Prod.ext
  · change (Normal.extended c) (Normal.geometryPart d k) =
      ε • (Normal.extended c) (Normal.geometryPart c k)
    rw [hGeom,map_smul]
  · funext i
    change Normal.slope d (k i).2 + (k i).1 • (ε • c.V) =
      ε • (Normal.slope c (k i).2 + (k i).1 • c.V)
    rw [hSlope,smul_add,smul_comm (k i).1 ε]

end MHDFourCusp.MHD.PressureWord.Recovery

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.recover_normal_units
