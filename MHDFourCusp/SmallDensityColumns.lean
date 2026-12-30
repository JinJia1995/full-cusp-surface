import MHDFourCusp.SmallDensityScale

/-!
# The columns are invariant under the change of units

Each occurrence of a commuted spacing or tilt in the measured energy
is paired with a polarization or a residual. This pairing moves the
factor ε between the two entries. The identity includes both the
geometric columns and the corrected transverse column at top order.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallDensity
open Cusp
open PressureRows (Chart Eigen)
open LowerMatrix (normalized)
open Cusp.Equivalence (Compare)

open SmallFrozen (Coeff scaleCoeff)
open StripNorm (testedDensity transverseColumns)
open Geometric (Gₐ Gᵢ)

variable (ε : ℝ) (c : Coeff) (w : Q)

private theorem move_factor (x : ℝ) (v : State) :
    x • ε • v = (ε*x) • v := by rw [smul_smul,mul_comm]

theorem Y_eq :
    (scaleCoeff ε c).Y (StripNorm.column w) = c.Y (StripNorm.column (scaled ε w)) := by
  funext i
  change w.2.2.2 i - w.2.1.2 i • ε • c.V =
    w.2.2.2 i - (ε*w.2.1.2 i) • c.V
  rw [move_factor]

theorem Z_eq :
    (scaleCoeff ε c).Z (StripNorm.column w) = c.Z (StripNorm.column (scaled ε w)) := by
  rw [Column.Coeff.Z,Y_eq]
  rfl

theorem B_eq :
    Corrected.B (scaleCoeff ε c) (StripNorm.column w) = Corrected.B c (StripNorm.column (scaled ε w)) := by
  funext i
  rw [Corrected.B,Corrected.B,Y_eq]
  have hr : (w.2.1.2 i / c.J) • ε • c.R = (ε*w.2.1.2 i / c.J) • c.R := by
    rw [move_factor,mul_div_assoc]
  exact congrArg (_ - ·) hr

theorem Ga_eq : Gₐ (scaleCoeff ε c) (StripNorm.column w) = Gₐ c (StripNorm.column (scaled ε w)) := by
  rw [Geometric.spacing_form,Geometric.spacing_form]
  simp only [scaled,scaleCoeff,StripNorm.column,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,move_factor]

theorem Gi_eq : Gᵢ (scaleCoeff ε c) (StripNorm.column w) = Gᵢ c (StripNorm.column (scaled ε w)) := by
  funext i
  rw [Gᵢ,Gᵢ,Y_eq,Cusp.Flux.geometric,Cusp.Flux.geometric]
  exact congrArg (_ - ·) (move_factor ε (w.2.1.2 i) c.R)

theorem tested_eq (N n : ℕ) (A : LocalEnergy.Form State) (r p : ℝ) :
    testedDensity N n (scaleCoeff ε c) A r w p =
      testedDensity N n c A r (scaled ε w) p := by
  unfold testedDensity transverseColumns
  rw [Ga_eq,Gi_eq,Z_eq,Y_eq,B_eq]
  rfl

end MHDFourCusp.MHD.PressureWord.SmallDensity
end
