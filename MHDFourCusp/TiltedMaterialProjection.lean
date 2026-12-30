import MHDFourCusp.TiltedRowNormalize
import MHDFourCusp.TiltedLowerQ0EndpointUnits

/-!
# Individual transverse outputs in physical and normalized units

Each transverse component of the rough test is needed on its own in
the material equation. Freezing this projection at the test point
allows it to pass through differentiation of operator coefficients.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
open Cusp Filter Topology
open PressureRows (Chart Axis Eigen)
open Recovery.Product
open SmallFrozen (scaleCoeff scaleQ)
open scoped ContDiff

def sideProjection (b : SmallFrozen.Coeff) (i : Axis) : Rows →L[ℝ] State :=
  (ContinuousLinearMap.proj i : PressureRows.Bundle →L[ℝ] State).comp
    ((ContinuousLinearMap.snd ℝ State PressureRows.Bundle).comp (frozenRoughCLM b))

theorem sideProjection_apply (b : SmallFrozen.Coeff) (i : Axis) (r : Rows) :
    sideProjection b i r = b.ehat (extract r) i := by
  change (frozenRoughCLM b r).2 i = _
  rw [frozenRoughCLM_apply]
  rfl

theorem sideProjection_bound (b : SmallFrozen.Coeff) (i : Axis) {P : ℝ}
    (hV : ‖b.V‖ ≤ P) (r : Rows) :
    ‖sideProjection b i r‖ ≤ (1+P) * ‖r‖ := by
  have hw : ‖r.2.2.2.1 i‖ ≤ ‖r‖ :=
    (norm_le_pi_norm r.2.2.2.1 i).trans ((norm_fst_le r.2.2.2).trans
      ((norm_snd_le r.2.2).trans ((norm_snd_le r.2).trans (norm_snd_le r))))
  have hk : ‖r.2.1.2.2 i‖ ≤ ‖r‖ :=
    (norm_le_pi_norm r.2.1.2.2 i).trans ((norm_snd_le r.2.1.2).trans
      ((norm_snd_le r.2.1).trans ((norm_fst_le r.2).trans (norm_snd_le r))))
  rw [sideProjection_apply]
  change ‖r.2.2.2.1 i - r.2.1.2.2 i • b.V‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,add_mul,one_mul,mul_comm P]
  exact add_le_add hw (mul_le_mul hk hV (norm_nonneg _) (norm_nonneg _))

theorem sideProjection_units (b : SmallFrozen.Coeff) (i : Axis)
    (e : Eigen) (p : InterceptParam) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt p.1) (ξ : Grad Q) :
    sideProjection (scaleCoeff ε b) i (tiltedCoeff (e.scaled ε) (physicalIntercept ε p) ξ) =
      sideProjection b i (tiltedCoeff e p (gradientUnits ε ξ)) := by
  have hmain (u : Grad Q) :
      frozenRoughTest (scaleCoeff ε b) (operator (e.scaled ε) (scaleQ ε p.1) u) =
        frozenRoughTest b (operator e p.1 (centralInput ε u)) := by
    rw [central_covariance e p.1 ε he hr]
    have h := (actual_tested_split b ε he (operator e p.1 (geometryInput u))
      (operator e p.1 (residualInput u))).2
    dsimp only at h
    rw [h]
    simp only [centralInput,map_add,map_smul,← frozenRoughCLM_apply]
  have h := hmain (physicalTiltedArrayCLM p.2.1 p.2.2 ξ)
  rw [← gradientUnits_central,mask_units] at h
  rw [sideProjection_apply,sideProjection_apply]
  exact congrArg (fun w : TestBlock => w.2 i) h

theorem sideProjection_forcing (b : SmallFrozen.Coeff) (i : Axis)
    (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    sideProjection (scaleCoeff ε b) i (forcing (e.scaled ε) (scaleQ ε z)) =
      (ε*ε) • sideProjection b i (forcing e z) := by
  have hk : (StripNorm.Frozen.forcing (symbols (e.scaled ε)) (scaleQ ε z)).2.2 i =
        ε * (StripNorm.Frozen.forcing (symbols e) z).2.2 i :=
    congrArg (fun r : Block => r.2.2 i) (SmallFrozen.forcing_scale he hr)
  simp only [sideProjection_apply,forcing,extract,StripNorm.Frozen.roughForcing,
    Column.Coeff.ehat,ordinary_wave_forcing_units e z ε he hr, hk,scaleCoeff,smul_sub,smul_smul]
  module

theorem sideProjection_coefficient {q : Chart} {p : Point} {e : Eigen} {ε P : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (heq : q.e = e.scaled ε)
    (hr : (symbols e).RegularAt (LowerMatrix.normalized ε (state q p)))
    (hV : ‖(c q p).V‖ ≤ P * ε^2) :
    ‖((symbols e).coeff (LowerMatrix.normalized ε (state q p))).V‖ ≤ P := by
  let b := (symbols e).coeff (LowerMatrix.normalized ε (state q p))
  rw [SmallDensity.chart_coeff he.ne' heq hr] at hV
  change ‖ε • b.V‖ ≤ _ at hV
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,sq,← mul_assoc,mul_comm _ ε] at hV
  have h : ‖b.V‖ ≤ P * ε := le_of_mul_le_mul_left hV he
  have hP : 0 ≤ P := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) he
  exact h.trans (mul_le_of_le_one_right hP he₁)

end MHDFourCusp.MHD.PressureWord.Top.LowerMaterial
end
