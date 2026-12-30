import MHDFourCusp.ValueAmplitudeIdentity
import UniformTest

set_option autoImplicit false
noncomputable section
namespace Cusp.ValueRate
open Normal Frame StripNorm Equivalence
open scoped ContDiff
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem amplitude_proj (b : Symbols ι E) (z : Q ι E) {a : ℝ} (ha : a ≠ 0) :
    ((amplitudeSymbols b a).coeff z).P = (b.coeff z).P := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [Column.Coeff.P, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smulRight_apply]
  change v - (a⁻¹ * b.ℓ v) • a • b.R (Symbols.uk z) =
    v - b.ℓ v • b.R (Symbols.uk z)
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha, one_mul]

theorem amplitude_test {b : Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
    {K : Set (Q ι E)} {M H a : ℝ} (g : UniformTest b S K M H)
    (ha : 0 < a) (hu : a ≤ 1) :
    UniformTest (amplitudeSymbols b a) S K (M/a^2) H := by
  have ha2 : 0 < a^2 := sq_pos_of_pos ha
  have hu2 : a^2 ≤ 1 := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hu)]
  have hM : M ≤ M/a^2 :=
    (le_div_iff₀ ha2).mpr (mul_le_of_le_one_right (zero_le_one.trans g.major) hu2)
  refine ⟨g.major.trans hM,g.metric,(fun z hz => amplitudeRegular (g.regular z hz) a),?_,?_,
    g.form,g.symm⟩
  · obtain ⟨δ,hδ,hg⟩ := g.estimates
    refine ⟨δ,hδ,fun z hz hj hj' => ?_⟩
    obtain ⟨hb,hl⟩ := hg z hz hj hj'
    refine ⟨⟨g.major.trans hM,hb.normal.trans hM,hb.transverse.trans hM,?_,?_,?_,?_,
      hb.slope.trans hM,hb.scaled.trans hM⟩,?_⟩
    · rw [amplitude_proj b z ha.ne']; exact hb.recover.trans hM
    · rw [amplitude_proj b z ha.ne']; exact hb.projection.trans hM
    · change ‖a⁻¹ • b.ℓ‖^2 ≤ M/a^2
      have hh := pow_le_pow_left₀ (norm_nonneg (a⁻¹ • b.ℓ)) (norm_smul_le a⁻¹ b.ℓ) 2
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), mul_pow, inv_pow,
        ← div_eq_inv_mul] at hh
      exact hh.trans (div_le_div_of_nonneg_right hb.label ha2.le)
    · change ‖a • b.R (Symbols.uk z)‖^2 ≤ M/a^2
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _) hu2).trans (hb.polar.trans hM)
    · intro v hv
      change a⁻¹ * b.ℓ v = 0 at hv
      rw [amplitude_proj b z ha.ne']
      exact hl v ((mul_eq_zero.mp hv).resolve_left (inv_ne_zero ha.ne'))
  · intro z hz
    have hei (i : ι) : ((amplitudeSymbols b a).coeff z).Ri i = a • (b.coeff z).Ri i := by
      rw [Symbols.coeff_Ri, Symbols.coeff_Ri]
      change fderiv ℝ (fun x => a • b.R x) (Symbols.uk z) (0,Pi.single i 1) = _
      rw [fderiv_const_smul (c := a) ((g.regular z hz).R.differentiableAt (by simp))]
      rfl
    refine le_trans (Finset.sum_le_sum fun i _ => ?_) ((g.slopes z hz).trans hM)
    rw [hei,norm_smul,Real.norm_eq_abs,abs_of_pos ha,mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hu2

end Cusp.ValueRate
end

#print axioms Cusp.ValueRate.amplitude_test
