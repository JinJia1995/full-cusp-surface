import MHDFourCusp.FieldReduction
import MHDFourCusp.FieldDisplacement

/-!
# The critical time difference in terms of six profile integrals
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}

def reduced (V : ℝ → ℝ) (q b : ℝ) (i : Family) :=
  Y b i * V q + interaction V q b i / strength V q

def commonTime (V : ℝ → ℝ) (q : ℝ) := 1/(strength V q * Hf b₀)

theorem Shape.time_positive (h : Shape V q) : 0 < commonTime V q :=
  one_div_pos.mpr (mul_pos h.amplitude (Hf_pos critical_mem))

theorem critical_time (h : Shape V q) :
    1/(strength V q * Hs b₀) = commonTime V q := by
  have e := time_difference critical_mem h.amplitude
  rw [critical_sq,root_zero,_root_.zero_div] at e
  exact (sub_eq_zero.mp e).symm

theorem Shape.shift_expansion (h : Shape V q) (hb : b ∈ fields) {i : Family} (hi : i.sign = 1) :
    shift b V q i = 1/(strength V q * weight b i) * reduced V q b i := by
  have e : genuine i (background b)*proj b i = weight b i := by
    rw [proj,← mul_div_assoc,mul_one,genuine_weight hb,hi,one_mul]
  have ha : label q i = q := by rw [label,hi,one_mul]
  simp only [shift,ha,B_eq V q hb,h.Q_eq hb,e,reduced,Y]
  have hm := h.amplitude
  have hw := weight_pos hb i
  field_simp
  ring

theorem Shape.sigma_eq (h : Shape V q) :
    sigma V q b₀ = commonTime V q *
      (reduced V q b₀ .rightFast - reduced V q b₀ .rightSlow) := by
  rw [sigma,h.shift_expansion critical_mem (rfl : Family.rightFast.sign = 1),
    h.shift_expansion critical_mem (rfl : Family.rightSlow.sign = 1),
    weight_fast _ rfl,weight_slow _ rfl,critical_time h,mul_sub,commonTime]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.time_positive
#print axioms MHDFourCusp.MHD.General.SingleBump.critical_time
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.shift_expansion
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.sigma_eq
