import MHDFourCusp.FieldCoefficients

/-!
# The local quadratic contribution in the pressure direction
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}

def pressureAxis := Prescribed.acoustic 1 0

theorem pressure_sum (hb : b ∈ fields) :
    pressureAxis = ∑ j, proj b j • col b j := by
  have hm : pressureAxis ∈ PlaneBlock.tangent := by
    simp [pressureAxis,Prescribed.acoustic,PlaneBlock.mem_tangent]
  rw [PlaneBlock.decompose (background_oblique hb) (background_mag2 b) hm]
  apply Finset.sum_congr rfl
  intro j _
  rw [pressure_dual j hb]
  simp [pressureAxis,Prescribed.acoustic,proj,col]

theorem pulse_axis (V : ℝ → ℝ) : pulse V = fun y => V y • pressureAxis := by
  funext y
  simp only [pulse,Prescribed.pair,pressureAxis,Pi.zero_apply]
  simpa only [zero_smul,add_zero] using Prescribed.acoustic_split (V y) 0

def localTerm (V : ℝ → ℝ) (q b : ℝ) (i j k : Family) :=
  -(strength V q)*V q*E b i j k*proj b j*proj b k

theorem Shape.initial_term (h : Shape V q) (hb : b ∈ fields) (i : Family) :
    initialShift b (pulse V) i q = ∑ j, ∑ k, localTerm V q b i j k := by
  rw [initialShift,pulse_axis,deriv_smul_const (h.smooth.differentiable (by simp) q),
    pressure_sum hb]
  dsimp only
  rw [map_smul,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,smul_eq_mul,
    map_sum (fderiv ℝ (magnetosonicRow i) (background b)),ContinuousLinearMap.sum_apply,
    Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul,map_sum,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul,smul_eq_mul,localTerm,strength,E,dRow]
  ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.pressure_sum
#print axioms MHDFourCusp.MHD.General.SingleBump.pulse_axis
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.initial_term
