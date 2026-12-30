import MHDFourCusp.LowerMatrixUnits
import MHDFourCusp.PressureTopUniform

/-!
# Low derivatives and the frozen source in the original pressure units

Only the normal derivative of J is allowed to have size one.
In the frozen source the compatibility and V rows gain one power of ε.
The K row will be paired with the polarization, which supplies this power.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallCoefficient
open Cusp
open PressureRows (Chart)

structure Jet (z : Q) (d : Index → Q) (ε D : ℝ) : Prop where
  residual : ‖z.2.2‖ ≤ D * ε^2
  physical : ∀ j, ‖(d j).1‖ ≤ D * ε
  tilt : ∀ j, ‖(d j).2.1.2‖ ≤ D * ε
  weak : ∀ j, ‖(d j).2.2‖ ≤ D * ε^2
  label : |(d normalIndex).2.1.1| ≤ D
  other : ∀ j, j ≠ normalIndex → |(d j).2.1.1| ≤ D * ε

abbrev Low (q : Chart) (x : Point) (ε D : ℝ) :=
  Jet (state q x) (gradient (state q) x) ε D

structure Pieces (q : Chart) (x : Point) (ε D : ℝ) : Prop where
  v : ∀ α, ‖(Top.frozen q α x).v‖ ≤ (D*ε) * ‖((field q α x).v,(field q α x).w)‖
  compat : ∀ α i, ‖(Top.frozen q α x).compat i‖ ≤
    (D*ε) * ‖((field q α x).v,(field q α x).w)‖
  k : ∀ α i, |(Top.frozen q α x).k i| ≤ D * ‖((field q α x).v,(field q α x).w)‖

end MHDFourCusp.MHD.PressureWord.SmallCoefficient
end
