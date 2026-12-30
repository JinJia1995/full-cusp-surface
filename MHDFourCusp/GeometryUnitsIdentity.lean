import Corrected
import Geometric

/-! Covariance of the column and current variables under the change of label units.
The MHD coefficient normalization uses this exact field scaling. -/
set_option autoImplicit false
noncomputable section

namespace Cusp.Column.GeometryUnits
open scoped BigOperators
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def coefficients (ε : ℝ) (c : Coeff ι E) : Coeff ι E :=
  { c with R := ε • c.R, Ri := ε • c.Ri, V := ε • c.V, ℓ := ε⁻¹ • c.ℓ }

def data (ε : ℝ) (w : Data ι E) : Data ι E :=
  { w with j := ε*w.j, k := ε • w.k }

omit [Fintype ι] in
theorem Y_units (ε : ℝ) (c : Coeff ι E) (w : Data ι E) (i : ι) :
    c.Y (data ε w) i = (coefficients ε c).Y w i := by
  change w.w i - (ε * w.k i) • c.V = w.w i - w.k i • (ε • c.V)
  rw [smul_smul, mul_comm ε] <;> rfl

theorem Z_units (ε : ℝ) (c : Coeff ι E) (w : Data ι E) :
    c.Z (data ε w) = (coefficients ε c).Z w := by
  simp only [Coeff.Z, Y_units]
  rfl

theorem B_units (ε : ℝ) (c : Coeff ι E) (w : Data ι E) (i : ι) :
    Corrected.B c (data ε w) i = Corrected.B (coefficients ε c) w i := by
  simp only [Corrected.B, Y_units]
  change _ - ((ε * w.k i) / c.J) • c.R = _ - (w.k i / c.J) • (ε • c.R)
  rw [smul_smul, show (ε * w.k i) / c.J = (w.k i / c.J) * ε by ring]

theorem Gi_units (ε : ℝ) (c : Coeff ι E) (w : Data ι E) (i : ι) :
    Geometric.Gᵢ c (data ε w) i = Geometric.Gᵢ (coefficients ε c) w i := by
  simp only [Geometric.Gᵢ, Flux.geometric, Y_units]
  change _ - (ε * w.k i) • c.R = _ - w.k i • (ε • c.R)
  rw [smul_smul, mul_comm ε] <;> rfl

theorem Ga_units (ε : ℝ) (c : Coeff ι E) (w : Data ι E) :
    Geometric.Gₐ c (data ε w) = Geometric.Gₐ (coefficients ε c) w := by
  rw [Geometric.spacing_form, Geometric.spacing_form]
  change (c.J^2) • w.v + c.J • (∑ i, (ε * w.k i) • c.Ri i) -
    (ε*w.j) • c.R =
    (c.J^2) • w.v + c.J • (∑ i, w.k i • (ε • c.Ri i)) - w.j • (ε • c.R)
  rw [smul_smul, mul_comm w.j ε]
  have he : (∑ i : ι, (ε * w.k i) • c.Ri i) =
      ∑ i : ι, w.k i • (ε • c.Ri i) :=
    Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_comm ε]
  rw [he]

end Cusp.Column.GeometryUnits
end

#print axioms Cusp.Column.GeometryUnits.Z_units
#print axioms Cusp.Column.GeometryUnits.B_units
#print axioms Cusp.Column.GeometryUnits.Gi_units
#print axioms Cusp.Column.GeometryUnits.Ga_units
