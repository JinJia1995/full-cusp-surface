import MHDFourCusp.SmallFrozenScale

/-!
# Homogeneity of the undifferentiated source

The label row contributes one inverse power of ε to σᵤ. Its two
arguments provide two powers in return. Multiplication by the
polarization restores degree two in the V equation.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp Normal
open PressureRows (Eigen)

variable {ε : ℝ}

private theorem force_slope (ε : ℝ) (c : Coeff) :
    (scaleCoeff ε c).R + (scaleCoeff ε c).J • (scaleCoeff ε c).V =
      ε • (c.R + c.J • c.V) := by
  change ε • c.R + c.J • ε • c.V = _
  rw [smul_add, smul_comm c.J ε]

private theorem sigmaU_scale (he : ε ≠ 0) (c : Coeff) (m : Model) (u : State) :
    sigmaU (scaleCoeff ε c) (scaleModel ε m) (ε • u) = ε * sigmaU c m u := by
  simp only [sigmaU,scaleCoeff,scaleModel,Pi.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,← Finset.smul_sum,← smul_add,smul_eq_mul,
    mul_inv_cancel_left₀ he,mul_neg]

private theorem pair_scale (ε a : ℝ) (v : State) :
    (ε * a) • ε • v = ε • ε • a • v := by
  module

private theorem sourceV_scale (ε : ℝ) (c : Coeff) (m : Model) :
    sourceV (scaleCoeff ε c) (scaleModel ε m) = (ε*ε) • sourceV c m := by
  unfold sourceV
  rw [force_slope]
  simp only [scaleCoeff,scaleModel,Pi.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,← Finset.smul_sum,← smul_add,smul_sub, smul_eq_mul]
  simp only [pair_scale, ← Finset.smul_sum]
  module

theorem forcing_scale {e : Eigen} {z : Q} (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    StripNorm.Frozen.forcing (symbols (e.scaled ε)) (scaleQ ε z) =
      scaleOut ε (StripNorm.Frozen.forcing (symbols e) z) := by
  simp only [StripNorm.Frozen.forcing]
  rw [coeff_scale he hr, model_scale hr, force_slope, sourceV_scale, sigmaU_scale he]
  simp only [scaleOut, show (scaleModel ε ((symbols e).model z)).W =
    ε • ((symbols e).model z).W by rfl, Pi.smul_apply, sigmaU_scale he]
  simp only [scaleCoeff,scaleModel,Pi.smul_apply,map_smul,ContinuousLinearMap.smul_apply,
    smul_eq_mul,smul_add,smul_sub]
  apply Prod.ext
  · dsimp
    simp only [pair_scale, ← Finset.smul_sum]
    module
  · apply Prod.ext
    · funext i
      dsimp
      module
    · funext i
      dsimp
      ring

end MHDFourCusp.MHD.PressureWord.SmallFrozen
end
