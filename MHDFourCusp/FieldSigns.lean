import MHDFourCusp.FieldEstimate

/-!
# The one-sided variation bound for the difference of the two shifts
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General.SingleBump
open Cusp Set Filter Topology
open scoped ContDiff

variable {V : ℝ → ℝ} {q b : ℝ}

theorem Shape.reduced_fast (h : Shape V q) (hv : 0 ≤ V q) :
    reduced V q b₀ .rightFast ≤ 606/1000*V q +
      ((37+426)/(1000*ff) + 158/(1000*fs)) * tail V q := by
  obtain ⟨_,_,_,_,_,hy,z₁,z₂,z₃⟩ := table_fast
  have e := mul_le_mul_of_nonneg_right hy.2 hv
  have a := (abs_le.mp (h.weighted (a := 37) (by norm_num [ff]) gap_ff z₁
    (by decide) (by decide))).2
  have d := (abs_le.mp (h.weighted (a := 426) (by norm_num [ff]) gap_ff z₂
    (by decide) (by decide))).2
  have g := (abs_le.mp (h.weighted (a := 158) (by norm_num [fs]) gap_fs z₃
    (by decide) (by decide))).2
  simp only [reduced,interaction,three,add_div,others,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ]
  norm_num [ff,fs] at e a d g ⊢
  linarith only [e,a,d,g]

theorem Shape.reduced_slow (h : Shape V q) (hv : 0 ≤ V q) :
    2196/1000*V q - ((12+181)/(1000*fs) + 129/(1000*ss)) * tail V q ≤
      reduced V q b₀ .rightSlow := by
  obtain ⟨_,_,_,_,_,hy,z₁,z₂,z₃⟩ := table_slow
  have e := mul_le_mul_of_nonneg_right hy.1 hv
  have a := (abs_le.mp (h.weighted (a := 12) (by norm_num [fs]) gap_sf z₁
    (by decide) (by decide))).1
  have d := (abs_le.mp (h.weighted (a := 181) (by norm_num [fs]) gap_sf z₂
    (by decide) (by decide))).1
  have g := (abs_le.mp (h.weighted (a := 129) (by norm_num [ss]) gap_ss z₃
    (by decide) (by decide))).1
  simp only [reduced,interaction,three,add_div,others,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.cons_val_succ]
  norm_num [fs,ss] at e a d g ⊢
  linarith only [e,a,d,g]

theorem Shape.obstruction (h : Shape V q) (hv : 0 ≤ V q) :
    sigma V q b₀ / commonTime V q ≤ -1590/1000 * V q + 401/1000 * tail V q := by
  rw [h.sigma_eq,mul_div_cancel_left₀ _ h.time_positive.ne']
  have ef := h.reduced_fast hv
  have es := h.reduced_slow hv
  unfold ff fs at ef
  unfold fs ss at es
  linarith only [ef,es,tail_nonneg V q]

end MHDFourCusp.MHD.General.SingleBump
end

#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reduced_fast
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.reduced_slow
#print axioms MHDFourCusp.MHD.General.SingleBump.Shape.obstruction
