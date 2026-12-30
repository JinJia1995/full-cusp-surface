import MHDFourCusp.TiltedMovingPoleLaw
import MHDFourCusp.GeneralWaveColumn

/-!
# Physical components of the assigned fast or slow magnetosonic branch
-/
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
open Cusp Set Filter Topology
open FullBoundary (Development)
open FullCover (Angles)
open PressureRows (Chart Args db)
open CartesianEnergy (perturbedProblem)

open Roof (follow)

open scoped ContDiff
open PressureRows (Eigen)

theorem family_column {i : Family} {x : Args} {e₀ : Eigen} {d₀ : ℝ}
    (hd₀ : d₀ ≠ 0) (row : e₀.ℓ = Pressure.row d₀) (hu : x.1 ∈ Ω)
    (reg : e₀.Regular x)
    (simple : LinearMap.ker (e₀.M x).toLinearMap =
      Submodule.span ℝ ({e₀.vector x} : Set State))
    (sgn : 0 < i.sign * relative e₀ x)
    (gap : 0 < i.branch * ((relative e₀ x)^2 - alfvenSq (unit x.2) x.1)) :
    let r := physicalColumn e₀ d₀ x
    let n := unit x.2
    let U := x.1
    let c := homogeneous e₀ U n
    let w := c - velocity n U
    let b := magnetic n U
    let d := b^2 / rho U
    0 < i.sign * w ∧ 0 < i.branch * (w^2-d) ∧
    symbol U n r = c • r ∧
    (∀ v : State, symbol U n v = c • v → ∃ t : ℝ, t • r = v) ∧
    r p = gamma * U p ∧ velocity n r = w ∧ magnetic n r = 0 ∧ r S = 0 ∧
    ∀ j, r (mag j) = w^2/(w^2-d)*(U (mag j)-b*n j) ∧
      r (v j) = w*n j + (-(b*w))/(rho U*(w^2-d))*(U (mag j)-b*n j) := by
  intro r n U c w b d
  exact ⟨sgn,gap,column_eigen (d₀ := d₀) reg,column_simple hd₀ hu simple,
    rotated_column hu (unit_length x.2) (column_eigen (d₀ := d₀) reg) (w := w) rfl
      (right_ne_zero_of_mul sgn.ne') (right_ne_zero_of_mul gap.ne') (column_pressure row reg)⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Wave.Signed.family_column
