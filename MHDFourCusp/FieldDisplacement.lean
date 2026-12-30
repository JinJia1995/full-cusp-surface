import MHDFourCusp.FieldSlope
import MHDFourCusp.FieldSymmetry
import Mathlib.Analysis.Calculus.DSlope

/-!
# The first displacement of the transition field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}

/-- Σ, evaluated at the longitudinal field b, with d = b². -/
def sigma (V : ℝ → ℝ) (q b : ℝ) :=
  shift b V q .rightFast - shift b V q .rightSlow

/-- The quotient equals ν_V at b₀. Its denominator is bounded away
from zero even when the two leading times coincide. -/
def displacement (V : ℝ → ℝ) (q b : ℝ) :=
  -sigma V q b / coefficient b (strength V q)

def ν (V : ℝ → ℝ) (q : ℝ) := displacement V q b₀

theorem Shape.shift_on (h : Shape V q) (i : Family) :
    ContinuousOn (fun b => shift b V q i) fields := by
  obtain ⟨D,_,hs⟩ := support_radius h.plane
  rw [continuousOn_iff_continuous_restrict]
  refine shift_continuous (β := (Subtype.val : ↥fields → ℝ))
    (x := fun _ => q) (F := fun _ => V)
    (fun b => b.property) continuous_subtype_val (fun _ => h) ?_ (fun _ => hs) i
  intro n
  exact continuous_const (y := jet (φ := fun _ : Unit => pulse V) (fun _ => h.plane) n ())

theorem Shape.displacement_on (h : Shape V q) :
    ContinuousOn (displacement V q) fields :=
  ((h.shift_on .rightFast).sub (h.shift_on .rightSlow)).neg.div
    (coefficient_continuous h.amplitude) (fun _ hb => (coefficient_pos hb h.amplitude).ne')

theorem Shape.displacement_smooth (h : Shape V q) :
    ContDiffAt ℝ ∞ (displacement V q) b₀ :=
  ((shift_smooth h .rightFast).sub (shift_smooth h .rightSlow)).neg.div
    (coefficient_smooth h.amplitude) (coefficient_pos critical_mem h.amplitude).ne'

theorem Shape.first_correction (h : Shape V q) :
    let D := fun b => difference b (strength V q)
    0 < deriv D b₀ ∧ ν V q = -sigma V q b₀ / deriv D b₀ := by
  have e := (difference_derivative h.amplitude).deriv
  exact ⟨e.symm ▸ coefficient_pos critical_mem h.amplitude,by rw [e]; rfl⟩

theorem Shape.displacement_bound (h : Shape V q) :
    ∃ L > (0:ℝ), ∀ b ∈ fields, |displacement V q b - ν V q| ≤ L*|b-b₀| := by
  have e := (continuousOn_dslope critical_interior).mpr
    ⟨h.displacement_on,h.displacement_smooth.differentiableAt (by simp)⟩
  obtain ⟨A,bound⟩ := (show IsCompact fields from isCompact_Icc).exists_bound_of_continuousOn e
  refine ⟨max 1 A,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro b hb
  have he := (bound b hb).trans (le_max_right 1 A)
  rw [Real.norm_eq_abs] at he
  rw [ν,← sub_smul_dslope,smul_eq_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.shift_on
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.displacement_on
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.displacement_smooth
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.first_correction
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.displacement_bound
