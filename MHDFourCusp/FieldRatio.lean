import MHDFourCusp.FieldWeights

/-!
# A uniform ratio of the slow to the fast formation time
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

def ratio (b : ℝ) := Hf b / Hs b

private theorem numerators (hb : b ∈ fields) :
    1618/1000 * (8+9*(1618/1000:ℝ)^2) ≤ fast b*(8+9*r b^2) ∧
    fast b*(8+9*r b^2) ≤ 1630/1000 * (8+9*(1655/1000:ℝ)^2) ∧
    618/1000*(1618/1000:ℝ)^2*(9+8*(1618/1000:ℝ)^2) ≤
      slow b*r b^2*(9+8*r b^2) ∧
    slow b*r b^2*(9+8*r b^2) ≤ 630/1000*(1655/1000:ℝ)^2*(9+8*(1655/1000:ℝ)^2) := by
  obtain ⟨fl,fu⟩ := fast_bounds hb
  obtain ⟨sl,su⟩ := slow_bounds hb
  obtain ⟨rl,ru⟩ := r_bounds hb
  have hf := fast_pos hb
  have hs := slow_pos hb
  have hr := r_pos b
  refine ⟨?_,?_,?_,?_⟩ <;> gcongr

theorem ratio_bounds (hb : b ∈ fields) : 95/100 < ratio b ∧ ratio b < 111/100 := by
  obtain ⟨fl,fu,sl,su⟩ := numerators hb
  have hr := r_pos b
  have hs := slow_pos hb
  have h : 12*(1+r b^2)^2 ≠ 0 := by positivity
  rw [ratio,Hf,Hs,div_div_div_cancel_right₀ h,lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor
  · linarith only [fl,su]
  · linarith only [fu,sl]

theorem ratio_pos (hb : b ∈ fields) : 0 < ratio b :=
  div_pos (Hf_pos hb) (Hs_pos hb)

theorem ratio_space (hb : b ∈ fields) :
    91/100 < fast b - slow b*ratio b ∧ 91/100 < 2*(slow b*ratio b) := by
  have lo := mul_lt_mul'' (slow_bounds hb).1 (ratio_bounds hb).1 (by norm_num) (by norm_num)
  have hi := mul_lt_mul'' (slow_bounds hb).2 (ratio_bounds hb).2
    (slow_pos hb).le (ratio_pos hb).le
  constructor <;> linarith only [lo,hi,(fast_bounds hb).1]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.ratio_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.ratio_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.ratio_space
