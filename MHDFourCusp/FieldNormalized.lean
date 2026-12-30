import MHDFourCusp.FieldFastIntegrals
import MHDFourCusp.FieldSlowIntegrals
import MHDFourCusp.FieldSigns

/-!
# The dimensionless shift difference computed from the six certified integrals
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

open Bump (ψ q)
open MeasureTheory

def normalizedShift (i : Family) :=
  Y b₀ i + three i (fun j k => Z b₀ i j k * normCross i j k)

theorem shift_over_height (i : Family) :
    reduced ψ q b₀ i = ψ q * normalizedShift i := by
  have hh := bump.height bump_nonnegative
  have hm := Bump.m_pos
  simp only [normalizedShift,reduced,interaction,three,normCross,
    show strength ψ q = Bump.m from rfl]
  field_simp
  ring

theorem scaled_difference :
    sigma ψ q b₀ / (commonTime ψ q * ψ q) =
      normalizedShift .rightFast - normalizedShift .rightSlow := by
  have h := bump.height bump_nonnegative
  have t := bump.time_positive
  rw [bump.sigma_eq,shift_over_height,shift_over_height,← mul_sub,← mul_assoc,
    mul_div_cancel_left₀ _ (mul_pos t h).ne']

def Milli.enclosure {x : ℝ} {l u : ℤ} (h : Milli x l u) : Enclosure x :=
  ⟨l*1000000000,u*1000000000,true,by
    intro _
    norm_num [grid]
    constructor <;> linarith only [h.1,h.2]⟩

def fastEntry : Enclosure (normalizedShift .rightFast) :=
  let a := (ZBox .rightFast .leftFast .leftSlow).mul integral_1.enclosure
  let b := (ZBox .rightFast .leftFast .rightSlow).mul integral_2.enclosure
  let c := (ZBox .rightFast .leftSlow .rightSlow).mul integral_3.enclosure
  (YBox .rightFast).add ((a.add b).add c)

def slowEntry : Enclosure (normalizedShift .rightSlow) :=
  let a := (ZBox .rightSlow .leftFast .leftSlow).mul integral_4.enclosure
  let b := (ZBox .rightSlow .leftFast .rightFast).mul integral_5.enclosure
  let c := (ZBox .rightSlow .leftSlow .rightFast).mul integral_6.enclosure
  (YBox .rightSlow).add ((a.add b).add c)

theorem shift_bounds :
    Milli (sigma ψ q b₀ / (commonTime ψ q * ψ q)) (-1217) (-1210) := by
  rw [scaled_difference]
  exact (fastEntry.sub slowEntry).report (by decide +kernel)

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.shift_over_height
#print axioms MHDFourCusp.MHD.General.SingleBump.scaled_difference
#print axioms MHDFourCusp.MHD.General.SingleBump.shift_bounds
