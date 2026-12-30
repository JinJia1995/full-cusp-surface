import MHDFourCusp.EntranceInteriorSource
import GeoSourceBound

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1400000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The two untested geometric source vectors. The probes remain the
physical ones in the divergence, while these vectors are transformed
homogeneously under the row scaling. -/
def geoSourceMap (c : SmallFrozen.Coeff) : Rows →L[ℝ] TestBlock :=
  let j := ContinuousLinearMap.fst ℝ ℝ (Block × Block)
  let b := fine
  let v := (ContinuousLinearMap.fst ℝ State (PressureRows.Bundle × PressureRows.Slopes)).comp b
  let tail := (ContinuousLinearMap.snd ℝ State (PressureRows.Bundle × PressureRows.Slopes)).comp b
  let k := (ContinuousLinearMap.snd ℝ PressureRows.Bundle PressureRows.Slopes).comp tail
  let compat := (ContinuousLinearMap.fst ℝ PressureRows.Bundle PressureRows.Slopes).comp tail
  let rough := (ContinuousLinearMap.snd ℝ Block Block).comp (ContinuousLinearMap.snd ℝ ℝ (Block × Block))
  let w := ((ContinuousLinearMap.fst ℝ PressureRows.Bundle PressureRows.Slopes).comp
    (ContinuousLinearMap.snd ℝ State (PressureRows.Bundle × PressureRows.Slopes))).comp rough
  let ki := fun i => (ContinuousLinearMap.proj i).comp k
  let wi := fun i => (ContinuousLinearMap.proj i).comp w
  let ci := fun i => (ContinuousLinearMap.proj i).comp compat
  (c.J • v - j.smulRight c.R + c.J • ∑ i, (ki i).smulRight (c.Ri i)).prod
    (ContinuousLinearMap.pi fun i =>
      c.J • wi i - (ki i).smulRight (c.R+c.J • c.V) + c.M.comp (ci i))

theorem geoSourceMap_apply (c : SmallFrozen.Coeff) (r : Rows) :
    geoSourceMap c r =
      (StripNorm.geoSourceA c (extract r), StripNorm.geoSourceI c (extract r)) := by
  apply Prod.ext
  · simp [geoSourceMap,StripNorm.geoSourceA,extract,fine,ContinuousLinearMap.sum_apply]
  · funext i
    simp [geoSourceMap,StripNorm.geoSourceI,extract,fine]

theorem geoSourceMap_scale (c : SmallFrozen.Coeff) (ε a b : ℝ) (hab : b*ε = a) (r : Rows) :
    geoSourceMap (SmallFrozen.scaleCoeff ε c) (scaleRows a b r) = a • geoSourceMap c r := by
  rw [geoSourceMap_apply,geoSourceMap_apply]
  apply Prod.ext
  · change c.J • (a • r.2.1.1) - (b • r.1) • (ε • c.R) +
        c.J • (∑ i, (b • r.2.1.2.2 i) • ε • c.Ri i) =
      a • (c.J • r.2.1.1 - r.1 • c.R + c.J • (∑ i, r.2.1.2.2 i • c.Ri i))
    rw [← hab]
    simp only [Fin.sum_univ_two,smul_add,smul_sub,smul_eq_mul,smul_smul]
    module
  · funext i
    change c.J • (a • r.2.2.2.1 i) -
        (b • r.2.1.2.2 i) • (ε • c.R + c.J • ε • c.V) +
        c.M (a • r.2.1.2.1 i) =
      a • (c.J • r.2.2.2.1 i - r.2.1.2.2 i • (c.R + c.J • c.V) + c.M (r.2.1.2.1 i))
    rw [← hab]
    simp only [map_smul,smul_add,smul_sub,smul_eq_mul,smul_smul]
    module

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geoSourceMap_scale
