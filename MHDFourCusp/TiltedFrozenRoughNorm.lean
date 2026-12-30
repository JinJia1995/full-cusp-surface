import MHDFourCusp.TiltedFrozenFineNorm
import MHDFourCusp.TiltedUnitFineNorms

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)
local notation "B" => PressureRows.Bundle

def frozenRoughCLM (c : SmallFrozen.Coeff) : Rows →L[ℝ] TestBlock :=
  let tail := ContinuousLinearMap.snd ℝ ℝ (Block × Block)
  let rr := (ContinuousLinearMap.snd ℝ Block Block).comp tail
  let fn := (ContinuousLinearMap.fst ℝ Block Block).comp tail
  let w := (ContinuousLinearMap.fst ℝ B (Fin 2 → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ State (B × (Fin 2 → ℝ))).comp rr)
  let k := (ContinuousLinearMap.snd ℝ B (Fin 2 → ℝ)).comp
    ((ContinuousLinearMap.snd ℝ State (B × (Fin 2 → ℝ))).comp fn)
  let r := fun i : Fin 2 => (ContinuousLinearMap.proj i : B →L[ℝ] State).comp w -
    ((ContinuousLinearMap.proj i : (Fin 2 → ℝ) →L[ℝ] ℝ).comp k).smulRight c.V
  (∑ i, (c.C i).comp (r i)).prod (ContinuousLinearMap.pi r)

theorem frozenRoughCLM_apply (c : SmallFrozen.Coeff) (r : Rows) :
    frozenRoughCLM c r = frozenRoughTest c r := by
  apply Prod.ext
  · simp [frozenRoughCLM, frozenRoughTest, extract, Column.Coeff.ehat]
  · funext i
    simp [frozenRoughCLM, frozenRoughTest, extract, Column.Coeff.ehat]

/-- Differentiate the rows and apply the actual test held fixed at the basepoint. -/
theorem frozen_rough_column_line (e : Eigen) (c : SmallFrozen.Coeff)
    (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q) {s : ℝ} {d : Rows}
    (h : HasDerivAt (fun t => tiltedColumn e (Z t) (g t) (a t) u v) d s) :
    HasDerivAt (fun t => frozenRoughTest c (tiltedColumn e (Z t) (g t) (a t) u v))
      (frozenRoughCLM c d) s := by
  apply ((frozenRoughCLM c).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq
  exact Filter.Eventually.of_forall fun t =>
    (frozenRoughCLM_apply c (tiltedColumn e (Z t) (g t) (a t) u v)).symm

theorem frozen_rough_norm (c : SmallFrozen.Coeff) (r : Rows) {M : ℝ} (h : ‖r‖ ≤ M) :
    ‖frozenRoughTest c r‖ ≤ ‖frozenRoughCLM c‖ * M := by
  rw [← frozenRoughCLM_apply]
  exact ((frozenRoughCLM c).le_opNorm r).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg (frozenRoughCLM c)))

end MHDFourCusp.MHD.PressureWord.Recovery.Product
