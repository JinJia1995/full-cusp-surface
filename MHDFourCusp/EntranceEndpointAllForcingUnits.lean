import MHDFourCusp.TiltedColumnScale
import MHDFourCusp.SmallFrozenForcing

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Normal Filter Topology
open PressureRows (Eigen)
open SmallFrozen (scaleCoeff scaleModel scaleQ scaleOut)
open scoped ContDiff

theorem endpoint_sigmaU_units (ε : ℝ) (he : ε ≠ 0)
    (c : SmallFrozen.Coeff) (m : SmallFrozen.Model) (u : State) :
    sigmaU (scaleCoeff ε c) (scaleModel ε m) (ε • u) = ε * sigmaU c m u := by
  simp only [sigmaU,scaleCoeff,scaleModel,Pi.smul_apply,map_smul,
    ContinuousLinearMap.smul_apply,← Finset.smul_sum,← smul_add,smul_eq_mul,
    mul_inv_cancel_left₀ he,mul_neg]

/-- The native undifferentiated forcing has the same amplitude
covariance in its label, fine and rough rows. The scalar label
row retains ε, rather than ε², before testing. -/
theorem endpoint_forcing_all_units
    (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) :
    forcing (e.scaled ε) (scaleQ ε z) = scaleRows (ε*ε) ε (forcing e z) := by
  let b := symbols e
  let bP := symbols (e.scaled ε)
  let c := b.coeff z
  let m := b.model z
  let zP := scaleQ ε z
  have hc : bP.coeff zP = scaleCoeff ε c := SmallFrozen.coeff_scale he hr
  have hm : bP.model zP = scaleModel ε m := SmallFrozen.model_scale hr ε
  have hv : (scaleCoeff ε c).R + (scaleCoeff ε c).J • (scaleCoeff ε c).V =
      ε • (c.R + c.J • c.V) := by
    change ε • c.R + c.J • ε • c.V = _
    rw [smul_add,smul_comm c.J ε]
  have hlabel : StripNorm.Frozen.labelForcing bP zP =
      ε * StripNorm.Frozen.labelForcing b z := by
    unfold StripNorm.Frozen.labelForcing
    simp only [hc,hm]
    rw [hv,endpoint_sigmaU_units ε he]
    change m.L (ε • (c.R+c.J • c.V)) - c.J * (ε * sigmaU c m (c.R+c.J • c.V)) = _
    rw [map_smul,smul_eq_mul]
    ring
  have hwave (i : Fin 2) : StripNorm.Frozen.waveForcing bP zP i =
      (ε*ε) • StripNorm.Frozen.waveForcing b z i := by
    unfold StripNorm.Frozen.waveForcing
    simp only [hc,hm]
    rw [hv]
    change -m.MU (ε • m.W i) (ε • c.V) -
        (∑ j, m.DU j (ε • m.W i) (ε • m.W j)) -
        sigmaU (scaleCoeff ε c) (scaleModel ε m) (ε • m.W i) • ε • (c.R+c.J • c.V) = _
    rw [endpoint_sigmaU_units ε he]
    simp only [map_smul,ContinuousLinearMap.smul_apply,smul_smul,← Finset.smul_sum,
      smul_sub,smul_neg]
    module
  have hFine := SmallFrozen.forcing_scale he hr
  change StripNorm.Frozen.forcing bP zP = scaleOut ε (StripNorm.Frozen.forcing b z) at hFine
  change (StripNorm.Frozen.labelForcing bP zP,StripNorm.Frozen.forcing bP zP,StripNorm.Frozen.roughForcing bP zP) = _
  rw [hlabel,hFine]
  have hR (u : Block) : scaleBlock (ε*ε) ε u = scaleOut ε u := rfl
  have hWave : StripNorm.Frozen.waveForcing bP zP =
      (ε*ε) • StripNorm.Frozen.waveForcing b z := funext hwave
  change (ε * StripNorm.Frozen.labelForcing b z,
      scaleOut ε (StripNorm.Frozen.forcing b z), StripNorm.Frozen.roughForcing bP zP) =
    (ε * StripNorm.Frozen.labelForcing b z, scaleBlock (ε*ε) ε (StripNorm.Frozen.forcing b z),
      scaleBlock (ε*ε) ε (StripNorm.Frozen.roughForcing b z))
  rw [hR,hR]
  unfold StripNorm.Frozen.roughForcing
  rw [hWave,hFine]
  simp [scaleOut]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_forcing_all_units
