import MHDFourCusp.PressureOperator
import MHDFourCusp.ScaleSelection

/-!
# Changing units in the three frozen pressure rows

The change of label unit multiplies the right eigenvector by ε and
divides the label row by ε. We also write the physical state columns
as ε times new columns. In these variables the shift σ is unchanged.
The V and compatibility rows will carry two powers of ε and the K
row one power. We keep the spacing J and the tilt K in physical units.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp
open PressureRows (Eigen)
open scoped ContDiff

abbrev Coeff := Column.Coeff (Fin 2) State
abbrev Model := Normal.Model (Fin 2) State

def scaleQ (ε : ℝ) (z : Q) : Q := (z.1,z.2.1,ε • z.2.2)

def scaleOut (ε : ℝ) (r : Block) : Block :=
  ((ε*ε) • r.1,(ε*ε) • r.2.1,ε • r.2.2)

def scaleCoeff (ε : ℝ) (c : Coeff) : Coeff :=
  { c with R := ε • c.R, Ri := ε • c.Ri, V := ε • c.V, ℓ := ε⁻¹ • c.ℓ }

def scaleModel (ε : ℝ) (m : Model) : Model :=
  { m with W := ε • m.W, RU := ε • m.RU }

variable {ε : ℝ} {z : Q} {e : Eigen}

theorem regular_scale (hr : (symbols e).RegularAt z) (ε : ℝ) :
    (symbols (e.scaled ε)).RegularAt (scaleQ ε z) :=
  ⟨contDiffAt_const.smul hr.R,hr.Λ,hr.M,hr.D⟩

theorem vector_scale (hr : (symbols e).RegularAt z) (ε : ℝ) :
    fderiv ℝ (symbols (e.scaled ε)).R (Normal.Symbols.uk (scaleQ ε z)) =
      ε • fderiv ℝ (symbols e).R (Normal.Symbols.uk z) :=
  ((hr.R.differentiableAt (by simp)).hasFDerivAt.const_smul ε).fderiv

theorem coeff_scale (he : ε ≠ 0) (hr : (symbols e).RegularAt z) :
    (symbols (e.scaled ε)).coeff (scaleQ ε z) = scaleCoeff ε ((symbols e).coeff z) := by
  have hσ : ((symbols (e.scaled ε)).coeff (scaleQ ε z)).σ = ((symbols e).coeff z).σ := by
    let b := symbols e
    change -(ε⁻¹ * b.ℓ (b.M (Normal.Symbols.uk z) (ε • z.2.2.1) + ∑ i, b.D i z.1 (ε • z.2.2.2 i))) =
      -b.ℓ (b.M _ z.2.2.1 + ∑ i, b.D i z.1 (z.2.2.2 i))
    simp only [map_smul,← Finset.smul_sum,← smul_add,smul_eq_mul,inv_mul_cancel_left₀ he]
  have hRi : ((symbols (e.scaled ε)).coeff (scaleQ ε z)).Ri =
      ε • ((symbols e).coeff z).Ri := by
    funext i
    rw [Normal.Symbols.coeff_Ri,vector_scale hr]
    rfl
  unfold scaleCoeff
  rw [← hRi, ← hσ]
  rfl

theorem model_scale (hr : (symbols e).RegularAt z) (ε : ℝ) :
    (symbols (e.scaled ε)).model (scaleQ ε z) = scaleModel ε ((symbols e).model z) := by
  have hRU : ((symbols (e.scaled ε)).model (scaleQ ε z)).RU =
      ε • ((symbols e).model z).RU := by
    apply ContinuousLinearMap.ext
    intro v
    rw [Normal.Symbols.model_RU,vector_scale hr]
    rfl
  unfold scaleModel
  rw [← hRU]
  rfl

end MHDFourCusp.MHD.PressureWord.SmallFrozen
