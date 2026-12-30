import MHDFourCusp.PressureChart

/-! The pressure row and eigenvector use opposite amplitude units. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureRows.Eigen
variable {ε : ℝ}

/-- Pair the rescaled pressure row with the oppositely rescaled
right eigenvector. The tilted speed does not change. -/
def scaled (e : Eigen) (ε : ℝ) : Eigen :=
  ⟨ε⁻¹ • e.ℓ,e.speed,fun w => ε • e.vector w⟩

theorem scale_unit (he : ε ≠ 0) (e : Eigen) (w : Args) :
    (e.scaled ε).ℓ ((e.scaled ε).vector w) = e.ℓ (e.vector w) := by
  change ε⁻¹ * e.ℓ (ε • e.vector w) = _
  rw [map_smul,smul_eq_mul,inv_mul_cancel_left₀ he]

end MHDFourCusp.MHD.PressureRows.Eigen
end
#print axioms MHDFourCusp.MHD.PressureRows.Eigen.scale_unit
