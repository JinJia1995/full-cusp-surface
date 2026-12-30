import MHDFourCusp.RecoveryProductCoefficients

set_option autoImplicit false
noncomputable section

namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp
open PressureRows (Eigen)

/-- Native time column after dividing the equation by the local lapse.
The input arrays are fixed when differentiating in the coefficient. -/
def tiltedColumn (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q) : Rows :=
  g⁻¹ • (operator e z u - ∑ j, a j • operator e z (v j))

def tiltedUnitFine (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q) : Block :=
  g⁻¹ • (fine (unitOp e z u) - ∑ j, a j • fine (unitOp e z (v j)))

theorem tilted_fine_factor (e : Eigen) (z : Q) (g : ℝ) (a : Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q)
    (hut : u normalIndex = 0) (hug : ∀ k, (u k).2.1 = 0)
    (hvt : ∀ j, v j normalIndex = 0) (hvg : ∀ j k, (v j k).2.1 = 0) :
    fine (tiltedColumn e z g a u v) = z.2.1.1 • tiltedUnitFine e z g a u v := by
  have hV (j : Fin 2) := spacing_identity e z (v j) (hvt j) (hvg j)
  simp only [tiltedColumn, tiltedUnitFine, map_smul, map_sub, map_sum,
    spacing_identity e z u hut hug, hV]
  have he : (∑ j, a j • (z.2.1.1 • fine (unitOp e z (v j)))) =
      z.2.1.1 • ∑ j, a j • fine (unitOp e z (v j)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  rw [he, ← smul_sub, smul_comm]

/-- Product rule on any one-dimensional line in the tilted slice.
The derivative of J, not the physical frozen-time horizontal derivative,
appears here. This assertion puts no constraint on the rough row. -/
theorem tilted_fine_singleton (e : Eigen) (Z : ℝ → Q) (g : ℝ → ℝ) (a : ℝ → Fin 2 → ℝ)
    (u : Grad Q) (v : Fin 2 → Grad Q)
    (hut : u normalIndex = 0) (hug : ∀ k, (u k).2.1 = 0)
    (hvt : ∀ j, v j normalIndex = 0) (hvg : ∀ j k, (v j k).2.1 = 0)
    {s dJ : ℝ} {dF : Block}
    (hJ : HasDerivAt (fun t => (Z t).2.1.1) dJ s)
    (hF : HasDerivAt (fun t => tiltedUnitFine e (Z t) (g t) (a t) u v) dF s) :
    HasDerivAt (fun t => fine (tiltedColumn e (Z t) (g t) (a t) u v))
      (dJ • tiltedUnitFine e (Z s) (g s) (a s) u v + (Z s).2.1.1 • dF) s := by
  rw [add_comm]
  refine (hJ.smul hF).congr_of_eventuallyEq ?_
  exact Filter.Eventually.of_forall fun t => tilted_fine_factor e (Z t) (g t) (a t) u v hut hug hvt hvg

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.tilted_fine_singleton
