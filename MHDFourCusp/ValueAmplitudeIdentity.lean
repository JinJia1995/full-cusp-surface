import ValueRate

set_option autoImplicit false
noncomputable section
namespace Cusp.ValueRate
open Normal Frame FromGraph
open scoped ContDiff
variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def amplitudeSymbols (b : Symbols ι E) (a : ℝ) : Symbols ι E :=
  { b with R := fun w => a • b.R w, ℓ := a⁻¹ • b.ℓ }

abbrev valueRhs (b : Symbols ι E) := rhs b

omit [DecidableEq ι] in
theorem amplitudeRegular {b : Symbols ι E} {z : Q ι E} (hr : b.RegularAt z) (a : ℝ) :
    (amplitudeSymbols b a).RegularAt z :=
  ⟨hr.R.const_smul a, hr.Λ, hr.M, hr.D⟩

private theorem sigma_fixed (b : Symbols ι E) (z : Q ι E) (a : ℝ) :
    ((amplitudeSymbols b a).coeff z).σ = a⁻¹ * (b.coeff z).σ := by
  rw [Symbols.coeff_σ, Symbols.coeff_σ]
  simp only [amplitudeSymbols, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_neg]

theorem valueRhs_parts (e : Symbols ι E) (z : Q ι E) {a : ℝ} (ha : a ≠ 0) :
    valueRhs (amplitudeSymbols e a) z =
      (-Compatible.flux e z - (e.coeff z).σ •
        (e.coeff z).R, e.Λ (Normal.Symbols.uk z)) +
      a⁻¹ • (-(e.coeff z).σ • (z.2.1.1 • z.2.2.1),
        -z.2.1.1 * (e.coeff z).σ) := by
  have hflux : Compatible.flux (amplitudeSymbols e a) z =
      Compatible.flux e z := rfl
  let c := e.coeff z
  have hR : longitudinal (amplitudeSymbols e a) z = a • c.R + z.2.1.1 • z.2.2.1 := rfl
  have hσ : ((amplitudeSymbols e a).coeff z).σ = a⁻¹ * c.σ := sigma_fixed e z a
  have hc : a⁻¹ * c.σ * a = c.σ := by
    rw [mul_right_comm, inv_mul_cancel₀ ha, one_mul]
  unfold valueRhs rhs
  rw [hflux, hR, hσ]
  change (-Compatible.flux e z - (a⁻¹*c.σ) •
       (a • c.R + z.2.1.1 • z.2.2.1), e.Λ (Normal.Symbols.uk z) -
       z.2.1.1*(a⁻¹*c.σ)) = _
  refine Prod.ext ?_ ?_
  · change -Compatible.flux e z - (a⁻¹*c.σ) •
        (a • c.R + z.2.1.1 • z.2.2.1) =
      (-Compatible.flux e z - c.σ • c.R) +
        a⁻¹ • ((-c.σ) • (z.2.1.1 • z.2.2.1))
    simp only [smul_add, smul_smul, hc]
    module
  · change e.Λ (Normal.Symbols.uk z) - z.2.1.1*(a⁻¹*c.σ) =
      e.Λ (Normal.Symbols.uk z) + a⁻¹ * (-z.2.1.1*c.σ)
    ring

theorem valueRhs_two_point (e : Symbols ι E) (z : Q ι E) {a : ℝ} (ha : a ≠ 0) :
    a • valueRhs (amplitudeSymbols e a) z =
      (2-a) • valueRhs (amplitudeSymbols e 1) z + (2*(a-1)) • valueRhs (amplitudeSymbols e 2) z := by
  rw [valueRhs_parts e z ha, valueRhs_parts e z (by norm_num : (1:ℝ) ≠ 0),
    valueRhs_parts e z (by norm_num : (2:ℝ) ≠ 0)]
  simp only [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  apply Prod.ext
  · simp only [Prod.fst_add, Prod.smul_fst]
    norm_num <;> module
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    norm_num <;> ring


theorem valueRhs_two_point_deriv (e : Symbols ι E) (z : Q ι E) (hr : e.RegularAt z)
    {a : ℝ} (ha : a ≠ 0) (j : ℕ) :
    a • iteratedFDeriv ℝ j (valueRhs (amplitudeSymbols e a)) z =
      (2-a) • iteratedFDeriv ℝ j (valueRhs (amplitudeSymbols e 1)) z +
        (2*(a-1)) • iteratedFDeriv ℝ j (valueRhs (amplitudeSymbols e 2)) z := by
  have eq : (fun y => a • valueRhs (amplitudeSymbols e a) y) =
      (fun y => (2-a) • valueRhs (amplitudeSymbols e 1) y +
        (2*(a-1)) • valueRhs (amplitudeSymbols e 2) y) :=
    funext (fun y => valueRhs_two_point e y ha)
  have hs (b : ℝ) : ContDiffAt ℝ j (valueRhs (amplitudeSymbols e b)) z :=
    (ValueRate.rhs_smooth (amplitudeRegular hr b)).of_le (WithTop.coe_le_coe.mpr (le_top : (j : ℕ∞) ≤ ⊤))
  rw [← iteratedFDeriv_const_smul_apply' (hs a), eq,
    iteratedFDeriv_add_apply' ((hs 1).const_smul _) ((hs 2).const_smul _),
    iteratedFDeriv_const_smul_apply' (hs 1), iteratedFDeriv_const_smul_apply' (hs 2)]

end Cusp.ValueRate
end

#print axioms Cusp.ValueRate.valueRhs_two_point
#print axioms Cusp.ValueRate.valueRhs_two_point_deriv
