import MHDFourCusp.PressureGeometry
import MHDFourCusp.EntranceCurlRows

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Recovery.Product
open Cusp Column
open Column.Dir

/-- The spacing row of the geometric balance on a physical representation
of a pulled column. Only the normal geometry curl survives. -/
theorem geometric_spacing_with_curl (c : TimeCoeff) (X : Dir (Fin 2) → TimeData)
    (hRi : ∀ i, c.M (c.Ri i) = c.C i c.R) :
    let e := StripNorm.rowError c X
    Geometric.frozen c (fun ν => Geometric.Xa c (X ν)) (fun ν => (X ν).j) =
      c.J • e.v - e.j • c.R + c.J • (∑ i, e.k i • c.Ri i) +
        ∑ i, normalCurl X i • c.C i c.R := by
  intro e
  have hV : c.J • c.along (fun ν => (X ν).v) + c.M (X a).v +
      c.J • (∑ i, c.D i (X (y i)).v) +
      (∑ i, c.C i (∑ j, (X (y i)).k j • c.Ri j)) +
      c.s (X a) • c.R - c.J • (∑ i, c.s (X (y i)) • c.Ri i) = e.v := rfl
  have hstate : c.JL (fun ν => (X ν).v) +
      (∑ i, c.C i (∑ j, (X (y i)).k j • c.Ri j)) +
      c.s (X a) • c.R - c.J • (∑ i, c.s (X (y i)) • c.Ri i) = e.v := by
    rw [← hV, Coeff.JL, smul_add]
    abel
  have hj : c.D₀ (fun ν => (X ν).j) + c.J * c.s (X a) = e.j := rfl
  have hk (i : Fin 2) : c.D₀ (fun ν => (X ν).k i) =
      e.k i - c.J * c.s (X (y i)) := eq_sub_of_add_eq rfl
  have hks : c.JL (fun ν => ∑ i, (X ν).k i • c.Ri i) =
      (∑ i, (X a).k i • c.C i c.R) +
      c.J • ((∑ i, e.k i • c.Ri i) - c.J • (∑ i, c.s (X (y i)) • c.Ri i) +
        ∑ i, c.C i (∑ j, (X (y i)).k j • c.Ri j)) := by
    rw [Coeff.JL, ← c.D₀_C (fun ν => ∑ i, (X ν).k i • c.Ri i),
      c.D₀_sum (fun i ν => (X ν).k i • c.Ri i)]
    simp only [c.D₀_smul,hk,map_sum,map_smul,hRi,sub_smul,Finset.sum_sub_distrib,
      Finset.smul_sum,mul_smul]
  unfold Geometric.frozen Geometric.Xa
  rw [Geometric.JL_add_scaled, hks, ← hstate, ← hj]
  simp only [normalCurl,sub_smul,Finset.sum_sub_distrib,smul_add,smul_sub,add_smul,mul_smul]
  module

/-- The slope row has precisely the corrected B-row curl. No division by
spacing remains in its geometric source. -/
theorem geometric_slope_with_curl (q : PressureRows.Chart) (p : Point)
    (X : Dir (Fin 2) → TimeData) (hv : q.Valid p) (i : Fin 2) :
    let c := Top.c q p
    let e := StripNorm.rowError c X
    Geometric.frozen c (fun ν => c.Y (X ν) i) (fun ν => (X ν).k i) =
      (c.J • e.w i - e.k i • (c.R + c.J • c.V) + c.M (e.compat i)) +
        testedCurlB q p (normalCurl X) (transverseCurlK X) i := by
  intro c e
  have hR : c.M c.R = 0 := hv.base.eigen
  have hk : c.D₀ (fun ν => (X ν).k i) + c.J * c.s (X (y i)) = e.k i := rfl
  have he : Geometric.frozen c (fun ν => c.Y (X ν) i) (fun ν => (X ν).k i) =
      c.JL (fun ν => Corrected.B c (X ν) i) := by
    unfold Geometric.frozen Corrected.B
    rw [Corrected.JL_sub,clock_frozen_slope_from_k c X e i hv.positive hR hk,
      ← eq_sub_of_add_eq hk]
  rw [he,(tested_frozen_rows q p X hv).2 i]
  dsimp only [c,e]
  unfold Coeff.ehat
  simp only [smul_sub,smul_add,smul_comm c.J,sub_smul]
  module

end MHDFourCusp.MHD.PressureWord.Recovery.Product

#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometric_spacing_with_curl
#print axioms MHDFourCusp.MHD.PressureWord.Recovery.Product.geometric_slope_with_curl
