import MHDFourCusp.TiltedArrayPairing

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)
local notation "B" => PressureRows.Bundle

def frozenFineCLM (c : SmallFrozen.Coeff) : Block →L[ℝ] TestBlock :=
  let v := ContinuousLinearMap.fst ℝ State (B × (Fin 2 → ℝ))
  let tail := ContinuousLinearMap.snd ℝ State (B × (Fin 2 → ℝ))
  let w := (ContinuousLinearMap.fst ℝ B (Fin 2 → ℝ)).comp tail
  let k := (ContinuousLinearMap.snd ℝ B (Fin 2 → ℝ)).comp tail
  let evW := fun i : Fin 2 => (ContinuousLinearMap.proj i : B →L[ℝ] State).comp w
  let evK := fun i : Fin 2 =>
    (ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp k
  (c.M.comp (v + ∑ i, (c.C i).comp (evW i))).prod
    (ContinuousLinearMap.pi fun i : Fin 2 => c.M.comp (evW i) - (evK i).smulRight c.R)

theorem frozenFineCLM_apply (c : SmallFrozen.Coeff) (r : Rows) :
    frozenFineCLM c (fine r) = frozenFineTest c r := by
  apply Prod.ext
  · simp [frozenFineCLM, frozenFineTest, rowsFinePieces, Coupling.imageZ, fine]
  · funext i
    simp [frozenFineCLM, frozenFineTest, rowsFinePieces, Coupling.imageB, fine]

theorem frozen_fine_chart_singleton (e : Eigen) (c : SmallFrozen.Coeff)
    (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q)
    (hut : u normalIndex = 0) (hug : ∀ k, (u k).2.1 = 0)
    (hvt : ∀ j, v j normalIndex = 0) (hvg : ∀ j k, (v j k).2.1 = 0)
    {s dJ : ℝ} {dF : Block}
    (hJ : HasDerivAt (fun t => (Z t).2.1.1) dJ s)
    (hF : HasDerivAt (fun t => tiltedUnitFine e (Z t) (g t) (a t) u v) dF s) :
    HasDerivAt (fun t => frozenFineTest c (tiltedColumn e (Z t) (g t) (a t) u v))
      (frozenFineCLM c (dJ • tiltedUnitFine e (Z s) (g s) (a s) u v + (Z s).2.1.1 • dF)) s := by
  have h := tilted_fine_singleton e Z g a u v hut hug hvt hvg hJ hF
  apply ((frozenFineCLM c).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t => (frozenFineCLM_apply c (tiltedColumn e (Z t) (g t) (a t) u v)).symm

theorem frozen_fine_chart_singleton_norm (e : Eigen) (c : SmallFrozen.Coeff)
    (z : Q) (g : ℝ) (a : Fin 2 → ℝ) (u : Grad Q) (v : Fin 2 → Grad Q)
    {dJ H F G : ℝ} {dF : Block}
    (hJ : 0 ≤ z.2.1.1) (hJ1 : z.2.1.1 ≤ 1)
    (hdJ : |dJ| ≤ H * Real.sqrt z.2.1.1)
    (hu : ‖tiltedUnitFine e z g a u v‖ ≤ F) (hv : ‖dF‖ ≤ G) :
    ‖frozenFineCLM c (dJ • tiltedUnitFine e z g a u v + z.2.1.1 • dF)‖ ≤
      ‖frozenFineCLM c‖ * ((H * F + G) * Real.sqrt z.2.1.1) :=
  fine_state_test_sqrt (frozenFineCLM c) _ _ hJ hJ1 hdJ hu hv

end MHDFourCusp.MHD.PressureWord.Recovery.Product
