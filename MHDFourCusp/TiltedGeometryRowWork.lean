import MHDFourCusp.EntranceGeometryTime

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp

/-- The geometric work of a row tensor is linear in all five row
errors, with the actual test column held fixed. -/
def geomRowWork (c : TimeCoeff) (A : LocalEnergy.Form State) (u : TimeData) : Rows →ₗ[ℝ] ℝ where
  toFun r := GeoFlux.source c A u (extract r)
  map_add' r s := by
    simp only [GeoFlux.source, extract, Prod.fst_add, Prod.snd_add, Pi.add_apply, smul_add,
      add_smul, sub_eq_add_neg, neg_add, map_add, map_neg, mul_add, Finset.sum_add_distrib]
    abel
  map_smul' x r := by
    have hcomm (v : State) : c.J • x • v = x • c.J • v := smul_comm _ _ _
    simp only [RingHom.id_apply, GeoFlux.source, extract, Prod.smul_fst, Prod.smul_snd,
      Pi.smul_apply, smul_eq_mul, ← mul_smul, ← smul_assoc, smul_eq_mul]
    simp only [← smul_smul, ← Finset.smul_sum, hcomm, map_smul, ← smul_sub, ← smul_add,
      smul_eq_mul, Finset.mul_sum]
    ring_nf
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

@[simp] theorem geomRowWork_assemble (c : TimeCoeff) (A : LocalEnergy.Form State)
    (u : TimeData) (e : PressureEnergy.Errors) :
    geomRowWork c A u (assemble e) = GeoFlux.source c A u e := rfl

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geomRowWork_assemble
