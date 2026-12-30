import MHDFourCusp.FieldSpeedBounds

/-!
# The two compression weights from the physical symbol in (8.8)
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ} {i : Family}

def Hf (b : ℝ) := fast b * (8+9*r b^2) / (12*(1+r b^2)^2)

def Hs (b : ℝ) := slow b * r b^2 * (9+8*r b^2) / (12*(1+r b^2)^2)

def weight (b : ℝ) (i : Family) := if i.branch = 1 then Hf b else Hs b

theorem Hf_pos (hb : b ∈ fields) : 0 < Hf b := by
  have h := fast_pos hb
  unfold Hf
  positivity

theorem Hs_pos (hb : b ∈ fields) : 0 < Hs b := by
  have h := slow_pos hb
  have hr := r_pos b
  unfold Hs
  positivity

theorem weight_fast (b : ℝ) (hi : i.branch = 1) : weight b i = Hf b := if_pos hi

theorem weight_slow (b : ℝ) (hi : i.branch = -1) : weight b i = Hs b :=
  if_neg (by rw [hi]; norm_num)

theorem weight_pos (hb : b ∈ fields) (i : Family) : 0 < weight b i := by
  unfold weight
  split
  · exact Hf_pos hb
  · exact Hs_pos hb

private theorem compression_factor (c u : ℝ) :
    c/2*(3 - 1/(3*(1+u^2))) / (2*(1+u^2)) =
    c*(8+9*u^2) / (12*(1+u^2)^2) := by
  have h : 0 < 1+u^2 := by positivity
  field_simp
  ring

private theorem slow_factor (t s : ℝ) (ht : 0 < t) :
    s*(8+9*(-(1/t))^2) / (12*(1+(-(1/t))^2)^2) =
    s*t^2*(9+8*t^2) / (12*(1+t^2)^2) := by
  have h : 0 < 1+t^2 := by positivity
  have h' : 0 < 1+(-(1/t))^2 := by positivity
  field_simp
  ring

theorem genuine_weight (hb : b ∈ fields) (i : Family) :
    genuine i (background b) / (2*(1+w b i^2)) = i.sign * weight b i := by
  rw [pressure_genuine i hb, compression_factor]
  rcases i.branch_cases with hi|hi
  · rw [fast_c hb hi,w_fast hb hi,weight_fast b hi,Hf]
    ring
  · rw [slow_c hb hi,w_slow hb hi,slow_factor _ _ (r_pos b),weight_slow b hi,Hs]
    ring

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Hf_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.Hs_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.weight_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.weight_slow
#print axioms MHDFourCusp.MHD.General.SingleBump.weight_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.genuine_weight
