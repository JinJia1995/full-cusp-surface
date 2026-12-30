import MHDFourCusp.EntranceEndpointLinear
import MHDFourCusp.EntranceInteriorTestMaps
import MHDFourCusp.SmallFrozen

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1900000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Filter Topology
open PressureRows (Eigen)
open scoped ContDiff

/-- At fixed first gradients the entire fine residual has one
amplitude covariance, before any number of word derivatives.
The test is frozen at the eventual evaluation point. -/
theorem endpoint_native_test_value
    (e : Eigen) (z : Q) (c : SmallFrozen.Coeff)
    (η ξ : Grad Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z)
    (hMatch : SmallFrozen.Match ε (SmallFrozen.lines η) (SmallFrozen.lines ξ)) :
    frozenFineTest (SmallFrozen.scaleCoeff ε c)
      (forcing (e.scaled ε) (SmallFrozen.scaleQ ε z) -
        operator (e.scaled ε) (SmallFrozen.scaleQ ε z) η) =
      (ε*ε) • frozenFineTest c (forcing e z - operator e z ξ) := by
  let r := fine (forcing e z - operator e z ξ)
  let R : Rows := (0,r,0)
  have hFine : fine (forcing (e.scaled ε) (SmallFrozen.scaleQ ε z) -
      operator (e.scaled ε) (SmallFrozen.scaleQ ε z) η) = SmallFrozen.outMap ε r := by
    unfold r
    rw [map_sub,map_sub,map_sub]
    change StripNorm.Frozen.forcing (symbols (e.scaled ε)) (SmallFrozen.scaleQ ε z) -
      StripNorm.Frozen.principal (symbols (e.scaled ε)) none normalIndex sideIndex
        (SmallFrozen.scaleQ ε z,η) =
      SmallFrozen.outMap ε (StripNorm.Frozen.forcing (symbols e) z) -
      SmallFrozen.outMap ε (StripNorm.Frozen.principal (symbols e) none normalIndex sideIndex (z,ξ))
    rw [SmallFrozen.forcing_scale he hr,SmallFrozen.principal_scale he hr hMatch]
    rfl
  simp only [← frozenFineCLM_apply,hFine]
  have h := row_frozen_fine_scale ε (ε*ε) ε rfl c R
  simpa only [← frozenFineCLM_apply] using h

/-- Normalize the whole native endpoint before using the jet chain
expansion. The two separate amplitude estimates for its linear
geometry part and its nonlinear part follow from this same identity. -/
theorem endpoint_native_test_jet
    (e : Eigen) (z : Point → Q) (x : Point) (α : Word)
    (c : SmallFrozen.Coeff) (η ξ : Grad Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : ∀ᶠ y in 𝓝 x, (symbols e).RegularAt (z y))
    (hz : ContDiffAt ℝ ∞ z x)
    (hMatch : SmallFrozen.Match ε (SmallFrozen.lines η) (SmallFrozen.lines ξ)) :
    let Ephys := fun y => forcing (e.scaled ε) (SmallFrozen.scaleQ ε (z y)) -
      operator (e.scaled ε) (SmallFrozen.scaleQ ε (z y)) η
    let Enorm := fun y => forcing e (z y) - operator e (z y) ξ
    frozenFineTest (SmallFrozen.scaleCoeff ε c) (jet α Ephys x) =
      (ε*ε) • frozenFineTest c (jet α Enorm x) := by
  intro Ephys Enorm
  let LP := fineTestMap (SmallFrozen.scaleCoeff ε c)
  let LN := (ε*ε) • fineTestMap c
  have hPhys : ContDiffAt ℝ ∞ (SmallFrozen.scaleQ ε ∘ z) x :=
    hz.fst.prodMk (hz.snd.fst.prodMk (contDiffAt_const.smul hz.snd.snd))
  have hs : (symbols (e.scaled ε)).RegularAt (SmallFrozen.scaleQ ε (z x)) :=
    SmallFrozen.regular_scale hr.self_of_nhds ε
  have hP : ContDiffAt ℝ ∞ Ephys x :=
    ((forcing_smooth hs).comp x hPhys).sub
      (((op_smooth hs).comp x hPhys).clm_apply contDiffAt_const)
  have hN : ContDiffAt ℝ ∞ Enorm x :=
    ((forcing_smooth hr.self_of_nhds).comp x hz).sub
      (((op_smooth hr.self_of_nhds).comp x hz).clm_apply contDiffAt_const)
  have hE : (fun y => LP (Ephys y)) =ᶠ[𝓝 x] (fun y => LN (Enorm y)) := by
    filter_upwards [hr] with y hy
    change fineTestMap (SmallFrozen.scaleCoeff ε c) (Ephys y) =
      ((ε*ε) • fineTestMap c) (Enorm y)
    simpa only [fineTestMap_apply,ContinuousLinearMap.smul_apply] using
      endpoint_native_test_value e (z y) c η ξ ε he hy hMatch
  have hh := (jet_congr hE α).self_of_nhds
  rw [jet_linear hP LP,jet_linear hN LN] at hh
  change fineTestMap (SmallFrozen.scaleCoeff ε c) (jet α Ephys x) =
    ((ε*ε) • fineTestMap c) (jet α Enorm x) at hh
  simpa only [fineTestMap_apply,ContinuousLinearMap.smul_apply] using hh

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_native_test_value
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.endpoint_native_test_jet
