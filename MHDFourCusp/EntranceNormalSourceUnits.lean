import MHDFourCusp.EntranceNormalTangentBudget
import MHDFourCusp.EntranceInteriorNormalized
import MHDFourCusp.SmallFrozenForcing

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Chart Eigen Axis D dy)

/-- These are exactly the two source rows used by the normal inverse;
no rough-row or label-row bound is needed for this input. -/
def normalPair : Block →L[ℝ] H :=
  (ContinuousLinearMap.fst ℝ State (PressureRows.Bundle × PressureRows.Slopes)).prod
    ((ContinuousLinearMap.fst ℝ PressureRows.Bundle PressureRows.Slopes).comp
      (ContinuousLinearMap.snd ℝ State (PressureRows.Bundle × PressureRows.Slopes)))

def normalSourceRows : Rows →L[ℝ] H := normalPair.comp fine

theorem normalSourceRows_apply (r : Rows) :
    normalSourceRows r = ((extract r).v,(extract r).compat) := rfl

theorem normalSourceRows_scale (a b : ℝ) (r : Rows) :
    normalSourceRows (scaleRows a b r) = a • normalSourceRows r := rfl

/-- Normal recovery does not see the ε⁻¹ in the rough and scalar rows.
On the two fine rows the physical principal operator merely changes
the input units, including after the actual clock mask. -/
theorem normalSource_operator_units (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) (w : Grad Q) :
    normalSourceRows (operator (e.scaled ε) (SmallFrozen.scaleQ ε z) w) =
      normalSourceRows (operator e z (gradientUnits ε w)) := by
  simp only [central_covariance e z ε he hr,map_add,normalSourceRows_scale,
    one_smul,gradientUnits_central,centralInput,map_smul]

theorem normalSource_forcing_units (e : Eigen) (z : Q) (ε : ℝ) (he : ε ≠ 0)
    (hr : (symbols e).RegularAt z) :
    normalSourceRows (forcing (e.scaled ε) (SmallFrozen.scaleQ ε z)) =
      (ε*ε) • normalSourceRows (forcing e z) := by
  change normalPair (StripNorm.Frozen.forcing (symbols (e.scaled ε)) (SmallFrozen.scaleQ ε z)) = _
  rw [SmallFrozen.forcing_scale he hr] <;> rfl

/-- The identity uses the actual pulled pressure row and retains the
one physical lapse in the mask. -/
theorem entrance_normalSource_operator_units
    (q : Chart) (e : Eigen) (t : Point →L[ℝ] ℝ) (d₀ : Point) (g : Point → ℝ)
    (x : Point) (ε : ℝ) (he : ε ≠ 0) (heq : q.e = e.scaled ε)
    (h : (symbols e).RegularAt (LowerMatrix.normalized ε (state q (affineClock t d₀ g x))))
    (w : Grad Q) :
    let z := state q (affineClock t d₀ g x)
    let zN := LowerMatrix.normalized ε z
    let a := fun j : Axis => t x * D (dy j) g x
    normalSourceRows (entrancePressureOperator q t d₀ g x w) =
      normalSourceRows (operator e zN (physicalTiltedArrayCLM (g x) a (gradientUnits ε w))) := by
  intro z zN a
  have hz : SmallFrozen.scaleQ ε zN = z := by
    change SmallFrozen.scaleQ ε (LowerMatrix.normalized ε z) = z
    rcases z with ⟨v,j,b⟩
    simp [SmallFrozen.scaleQ,LowerMatrix.normalized,smul_smul,he]
  change normalSourceRows (operator q.e z (physicalTiltedArrayCLM (g x) a w)) = _
  rw [heq,← hz]
  have hr : (symbols e).RegularAt zN := h
  rw [normalSource_operator_units e zN ε he hr,mask_units]

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.entrance_normalSource_operator_units
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.normalSource_forcing_units
