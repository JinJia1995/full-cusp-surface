import MHDFourCusp.GeneralSpectrum

/-!
# Fast and slow speeds for a longitudinal field in the closed interval
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

/-- The positive root of w² − b² w − 1. -/
def r (b : ℝ) := (b^2 + Real.sqrt (b^4 + 4))/2

def fast (b : ℝ) := Real.sqrt (1 + r b)

def slow (b : ℝ) := Real.sqrt (1 - 1/r b)

theorem r_pos (b : ℝ) : 0 < r b := by unfold r; positivity

theorem w_fast (hb : b ∈ fields) {i : Family} (hi : i.branch = 1) :
    w b i = r b := by
  rw [w, sq_c i hb, background_sqSpeed, hi, r]
  ring

theorem r_relation (hb : b ∈ fields) : r b ^ 2 - b^2*r b = 1 := by
  simpa only [w_fast hb (rfl : Family.rightFast.branch = 1)] using
    w_relation .rightFast hb

theorem r_sub (hb : b ∈ fields) : r b - 1/r b = b^2 := by
  have hr := (r_pos b).ne'
  field_simp
  linarith only [r_relation hb]

theorem w_slow (hb : b ∈ fields) {i : Family} (hi : i.branch = -1) :
    w b i = -(1/r b) := by
  have e : w b i = b^2 - r b := by
    rw [w,sq_c i hb,background_sqSpeed,hi,r]
    ring
  linarith only [e,r_sub hb]

theorem r_add (hb : b ∈ fields) : r b + 1/r b = Real.sqrt (b^4+4) := by
  have h := r_sub hb
  unfold r at *
  linarith only [h]

theorem fast_c (hb : b ∈ fields) {i : Family} (hi : i.branch = 1) :
    c b i = i.sign * fast b := by
  have e : sqSpeed i (background b) = 1 + r b := by
    rw [← sq_c i hb,← w_fast hb hi,w]
    ring
  rw [c_eq,relSpeed,e,fast]

theorem slow_c (hb : b ∈ fields) {i : Family} (hi : i.branch = -1) :
    c b i = i.sign * slow b := by
  have e : sqSpeed i (background b) = 1 - 1/r b := by
    linarith only [sq_c i hb,show c b i^2 - 1 = -(1/r b) from w_slow hb hi]
  rw [c_eq,relSpeed,e,slow]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.r_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.w_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.r_relation
#print axioms MHDFourCusp.MHD.General.SingleBump.r_sub
#print axioms MHDFourCusp.MHD.General.SingleBump.w_slow
#print axioms MHDFourCusp.MHD.General.SingleBump.r_add
#print axioms MHDFourCusp.MHD.General.SingleBump.fast_c
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_c
