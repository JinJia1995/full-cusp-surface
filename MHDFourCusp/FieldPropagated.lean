import MHDFourCusp.FieldCrossing
import MHDFourCusp.FieldInitial

/-!
# The six propagated interaction terms at the positive label
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open MeasureTheory
open PlaneEquations (pair)
variable {V : ℝ → ℝ} {q b : ℝ}

def waveTerm (V : ℝ → ℝ) (q b : ℝ) (i j k : Family) :=
  pair i (background b) j k *
    ∫ t in Ioi (0:ℝ), overlap b (pulse V) i j k q t

theorem wave_zero (V : ℝ → ℝ) (q b : ℝ) (i j : Family) :
    waveTerm V q b i j j = 0 := by
  rw [waveTerm,PlaneEquations.pair_apply,sub_self,zero_mul,zero_mul]

theorem wave_swap (V : ℝ → ℝ) (q b : ℝ) (i j k : Family) :
    waveTerm V q b i j k = waveTerm V q b i k j := by
  have e : overlap b (pulse V) i k j q = overlap b (pulse V) i j k q :=
    funext fun _ => mul_comm _ _
  rw [waveTerm,waveTerm,PlaneEquations.pair_apply,PlaneEquations.pair_apply,e]
  ring

theorem slope_row (hb : b ∈ fields) (j : Family) (x : ℝ) :
    deriv (projection b (pulse V) j) x = proj b j * deriv V x := by
  rw [funext (pressure_projection (V := V) hb j),deriv_div_const,proj]
  ring

theorem wave_integral (hb : b ∈ fields) (V : ℝ → ℝ) (q : ℝ) (i j k : Family) :
    (∫ t in Ioi (0:ℝ), overlap b (pulse V) i j k q t) =
      proj b j * proj b k * crossing V q b i j k := by
  rw [crossing,← integral_const_mul]
  congr 1
  funext t
  rw [overlap_eq,slope_row hb,slope_row hb,Δ,Δ]
  ring

theorem wave_formula (hb : b ∈ fields) (V : ℝ → ℝ) (q : ℝ) (i j k : Family) :
    waveTerm V q b i j k = (c b k - c b j) * (E b i j k - E b i k j) *
      (proj b j * proj b k * crossing V q b i j k) := by
  rw [waveTerm,wave_integral hb,PlaneEquations.pair_apply]
  rfl

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.wave_zero
#print axioms MHDFourCusp.MHD.General.SingleBump.wave_swap
#print axioms MHDFourCusp.MHD.General.SingleBump.slope_row
#print axioms MHDFourCusp.MHD.General.SingleBump.wave_integral
#print axioms MHDFourCusp.MHD.General.SingleBump.wave_formula
