import MHDFourCusp.FieldWeights
import MHDFourCusp.FieldEnclosure

/-!
# Rational starting intervals at the critical field
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

theorem narrow_critical :
    1049633478923/1000000000000 < b₀^2 ∧ b₀^2 < 1049633478924/1000000000000 := by
  rw [critical_sq,← polynomial_strict.lt_iff_lt,← polynomial_strict.lt_iff_lt
    (a := d₀) (b := 1049633478924/1000000000000),root_zero]
  norm_num [polynomial]

theorem narrow_r :
    1654167265214/1000000000000 < r b₀ ∧ r b₀ < 1654167265216/1000000000000 := by
  have h := narrow_critical
  rw [← r_sub critical_mem] at h
  have mono : StrictMonoOn (fun x : ℝ => x-1/x) (Ioi 0) := by
    intro x hx y _ hy
    exact sub_lt_sub hy (one_div_lt_one_div_of_lt hx hy)
  constructor
  · by_contra! hn
    have he := mono.monotoneOn (mem_Ioi.mpr (r_pos b₀))
      (show (1654167265214/1000000000000:ℝ) ∈ Ioi 0 by norm_num) hn
    linarith only [h.1,he]
  · by_contra! hn
    have he := mono.monotoneOn (show (1654167265216/1000000000000:ℝ) ∈ Ioi 0 by norm_num)
      (mem_Ioi.mpr (r_pos b₀)) hn
    linarith only [h.2,he]

theorem narrow_fast :
    1629161522137/1000000000000 < fast b₀ ∧ fast b₀ < 1629161522139/1000000000000 := by
  have hr := r_pos b₀
  rw [fast,Real.lt_sqrt (by norm_num),Real.sqrt_lt (by positivity) (by norm_num)]
  constructor <;> linarith only [narrow_r.1,narrow_r.2]

theorem narrow_slow :
    628861044832/1000000000000 < slow b₀ ∧ slow b₀ < 628861044834/1000000000000 := by
  obtain ⟨hl,hh⟩ := narrow_r
  have lo := one_div_lt_one_div_of_lt (by norm_num) hl
  have hi := one_div_lt_one_div_of_lt (r_pos b₀) hh
  rw [slow,Real.lt_sqrt (by norm_num),Real.sqrt_lt (by linarith only [lo]) (by norm_num)]
  constructor <;> linarith only [lo,hi]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.narrow_critical
#print axioms MHDFourCusp.MHD.General.SingleBump.narrow_r
#print axioms MHDFourCusp.MHD.General.SingleBump.narrow_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.narrow_slow
