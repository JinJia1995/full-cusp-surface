import MHDFourCusp.FieldQuadrature
import MHDFourCusp.FieldSigns

/-!
# The two scales and the six ray ratios for remote changes of pressure
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

namespace Remote
open Bump (ψ q)

def ell : ℝ := 1/10000
def width : ℝ := 1/200
def offset : ℝ := 1/2
def point := ell*q
def ratio := (fast b₀ - slow b₀)/(2*fast b₀)
def centerAt (r : ℝ) := point + r*offset

theorem ell_pos : 0 < ell := by norm_num [ell]
theorem width_pos : 0 < width := by norm_num [width]
theorem point_range : 0 < point ∧ point < 1/10000 :=
  ⟨mul_pos ell_pos Bump.q_pos,by
    simpa only [point,ell,mul_one] using mul_lt_mul_of_pos_left Bump.q_lt_one ell_pos⟩

theorem ratio_range : 306/1000 < ratio ∧ ratio < 308/1000 := by
  have hf : 0 < 2*fast b₀ := by linarith only [narrow_fast.1]
  rw [ratio,lt_div_iff₀ hf,div_lt_iff₀ hf]
  constructor <;> linarith only [narrow_fast.1,narrow_fast.2,narrow_slow.1,narrow_slow.2]

theorem ratio_pos : 0 < ratio := by linarith only [ratio_range.1]

theorem same_ray : rayRatio .rightFast .leftFast .rightSlow = ratio := by
  rw [rayRatio,Δ,Δ,fast_c critical_mem rfl,slow_c critical_mem rfl,fast_c critical_mem rfl]
  norm_num [Family.sign,ratio]
  ring_nf

def Ordinary (r : ℝ) : Prop := 44/100 ≤ |r| ∧ |r| ≤ 80/100

private theorem pos_test {i j k : Family}
    (h : (ratioBox i j k).gives 440 800 = true) : Ordinary (rayRatio i j k) := by
  have e := (ratioBox i j k).report h
  norm_num [Milli] at e
  rw [Ordinary,abs_of_pos (by linarith only [e] : 0 < rayRatio i j k)]
  constructor <;> linarith only [e]

private theorem neg_test {i j k : Family}
    (h : (ratioBox i j k).gives (-800) (-440) = true) : Ordinary (rayRatio i j k) := by
  have e := (ratioBox i j k).report h
  norm_num [Milli] at e
  rw [Ordinary,abs_of_neg (by linarith only [e] : rayRatio i j k < 0)]
  constructor <;> linarith only [e]

theorem ordinary_five :
    Ordinary (rayRatio .rightFast .leftFast .leftSlow) ∧
    Ordinary (rayRatio .rightFast .leftSlow .rightSlow) ∧
    Ordinary (rayRatio .rightSlow .leftFast .leftSlow) ∧
    Ordinary (rayRatio .rightSlow .leftFast .rightFast) ∧
    Ordinary (rayRatio .rightSlow .leftSlow .rightFast) :=
  ⟨pos_test (by decide +kernel),pos_test (by decide +kernel),pos_test (by decide +kernel),
    neg_test (by decide +kernel),neg_test (by decide +kernel)⟩

end Remote

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ell_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.width_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.point_range
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ratio_range
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ratio_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.same_ray
#print axioms MHDFourCusp.MHD.General.SingleBump.Remote.ordinary_five
