import MHDFourCusp.FieldSpeeds

/-!
# Rational bounds at both ends of the magnetic interval
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {b : ℝ}

theorem r_bounds (hb : b ∈ fields) : 1618/1000 < r b ∧ r b < 1655/1000 := by
  have h := (mem_fields.mp hb).2
  rw [← r_sub hb] at h
  have mono : StrictMonoOn (fun x : ℝ => x-1/x) (Ioi 0) := by
    intro x hx y _ hy
    exact sub_lt_sub hy (one_div_lt_one_div_of_lt hx hy)
  constructor
  · by_contra! hn
    have he := mono.monotoneOn (mem_Ioi.mpr (r_pos b))
      (show (1618/1000:ℝ) ∈ Ioi 0 by norm_num) hn
    linarith only [h.1,he]
  · by_contra! hn
    have he := mono.monotoneOn (show (1655/1000:ℝ) ∈ Ioi 0 by norm_num)
      (mem_Ioi.mpr (r_pos b)) hn
    linarith only [h.2,he]

theorem slow_sq_bounds (hb : b ∈ fields) :
    (618/1000:ℝ)^2 < 1-1/r b ∧ 1-1/r b < (630/1000:ℝ)^2 := by
  obtain ⟨hl,hh⟩ := r_bounds hb
  have lo := one_div_lt_one_div_of_lt (by norm_num) hl
  have hi := one_div_lt_one_div_of_lt (r_pos b) hh
  constructor <;> linarith only [lo,hi]

theorem fast_bounds (hb : b ∈ fields) : 1618/1000 < fast b ∧ fast b < 1630/1000 := by
  have hr := r_pos b
  rw [fast,Real.lt_sqrt (by norm_num),Real.sqrt_lt (by positivity) (by norm_num)]
  constructor <;> linarith only [(r_bounds hb).1,(r_bounds hb).2]

theorem slow_bounds (hb : b ∈ fields) : 618/1000 < slow b ∧ slow b < 630/1000 := by
  have e := slow_sq_bounds hb
  rw [slow,Real.lt_sqrt (by norm_num),Real.sqrt_lt
    ((sq_nonneg _).trans e.1.le) (by norm_num)]
  exact e

theorem fast_sq (b : ℝ) : fast b ^ 2 = 1+r b :=
  Real.sq_sqrt (add_nonneg zero_le_one (r_pos b).le)

theorem slow_sq (hb : b ∈ fields) : slow b ^ 2 = 1-1/r b :=
  Real.sq_sqrt ((sq_nonneg _).trans (slow_sq_bounds hb).1.le)

theorem fast_pos (hb : b ∈ fields) : 0 < fast b :=
  lt_trans (by norm_num) (fast_bounds hb).1

theorem slow_pos (hb : b ∈ fields) : 0 < slow b :=
  lt_trans (by norm_num) (slow_bounds hb).1

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.r_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_sq_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.fast_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_bounds
#print axioms MHDFourCusp.MHD.General.SingleBump.fast_sq
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_sq
#print axioms MHDFourCusp.MHD.General.SingleBump.fast_pos
#print axioms MHDFourCusp.MHD.General.SingleBump.slow_pos
