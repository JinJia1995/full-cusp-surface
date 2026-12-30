import MHDFourCusp.PressureTopUniform
import MHDFourCusp.ScaleSelection

/-!
# Coefficients in a pressure chart with small amplitude

The first derivative of the spacing in the label direction can be of
order one. It is kept separate from the other three derivatives. The
matrices and the eigenvector depend only on the state and the tilt, so
this exception does not enter any of their derivative estimates.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallChange
open Cusp Top
open PressureRows (Chart)
open PressureEnergy (Dir partialD)

/-- Pointwise bounds in the physical units of the chart. -/
structure Bounds (q : Chart) (x : Point) (ε P : ℝ) : Prop where
  one : 1 ≤ P
  M : ‖(c q x).M‖ ≤ P
  D : ∀ i, ‖(c q x).D i‖ ≤ P
  C : ∀ i, ‖(c q x).C i‖ ≤ P
  R : ‖(c q x).R‖ ≤ P * ε
  V : ‖(c q x).V‖ ≤ P * ε^2
  ell : ‖(c q x).ℓ‖ ≤ P / ε
  sigma : |(c q x).σ| ≤ P * ε
  dM : ∀ j, ‖((base q).change x j).M‖ ≤ P * ε
  dD : ∀ j i, ‖partialD j (fun z => (c q z).D i) x‖ ≤ P * ε
  dC : ∀ j i, ‖((base q).change x j).C i‖ ≤ P * ε
  dR : ∀ j, ‖Top.dR q x j‖ ≤ P * ε^2
  dV : ∀ j, ‖((base q).change x j).V‖ ≤ P * ε^2
  dSigma : ∀ j, |partialD j (fun z => (c q z).σ) x| ≤ P * ε
  dJ : ∀ j : Dir, j ≠ .a → |Top.dJ q x j| ≤ P * ε
  dJa : |Top.dJ q x .a| ≤ P

end MHDFourCusp.MHD.PressureWord.SmallChange
end
