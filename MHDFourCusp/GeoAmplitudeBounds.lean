import GeoFormCost
import GeoRange
import MHDFourCusp.ValueAmplitudeIdentity
set_option autoImplicit false
noncomputable section
namespace Cusp.ValueRate
open Cusp Set
open scoped ContDiff BigOperators
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "Q" => Frame.Q (Fin 2) E

private theorem fderiv_smul_nonzero {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (x : X) {a : ℝ} (ha : a ≠ 0) :
    fderiv ℝ (fun y => a • f y) x = a • fderiv ℝ f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · exact fderiv_const_smul hf a
  · have hg : ¬ DifferentiableAt ℝ (fun y => a • f y) x := by
      intro hg
      have hi := hg.const_smul a⁻¹
      apply hf
      convert hi using 1
      funext y
      rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
    rw [fderiv_zero_of_not_differentiableAt hf,
      fderiv_zero_of_not_differentiableAt hg, smul_zero]

private theorem fixed_vector_derivative_global (e : Normal.Symbols (Fin 2) E) (z : Q)
    {ε : ℝ} (he : ε ≠ 0) :
    fderiv ℝ (amplitudeSymbols e ε).R (Normal.Symbols.uk z) =
      ε • fderiv ℝ e.R (Normal.Symbols.uk z) :=
  fderiv_smul_nonzero e.R (Normal.Symbols.uk z) he

private theorem sigma_fixed_aux (e : Normal.Symbols (Fin 2) E) (z : Q) (ε : ℝ) :
    ((amplitudeSymbols e ε).coeff z).σ = ε⁻¹ * (e.coeff z).σ := by
  rw [Normal.Symbols.coeff_σ, Normal.Symbols.coeff_σ]
  simp only [amplitudeSymbols, ContinuousLinearMap.smul_apply, smul_eq_mul, mul_neg]


theorem geo_range_scaled {e : Normal.Symbols (Fin 2) E} {K : Set Q} {D P ε : ℝ}
    (g : StripNorm.GeoRange e K D P)
    (hD : 0 ≤ D) (he : 0 < ε) (hu : ε ≤ 1) :
    StripNorm.GeoRange (amplitudeSymbols e ε) K D (P/ε) := by
  have hP : 0 ≤ P := zero_le_one.trans g.first.one
  have hp : P ≤ P/ε := (le_div_iff₀ he).mpr (mul_le_of_le_one_right hP hu)
  have hRt : (fun z : Q => ((amplitudeSymbols e ε).coeff z).R) =
      (fun z => ε • (e.coeff z).R) := rfl
  have hRi (i : Fin 2) : (fun z : Q => ((amplitudeSymbols e ε).coeff z).Ri i) =
      (fun z => ε • (e.coeff z).Ri i) := by
    funext z
    rw [Normal.Symbols.coeff_Ri, Normal.Symbols.coeff_Ri, fixed_vector_derivative_global e z he.ne']
    rfl
  have shrink {x : ℝ} (hx : x ≤ P) : ε * x ≤ P/ε :=
    ((mul_le_mul_of_nonneg_left hx he.le).trans (mul_le_of_le_one_left hP hu)).trans hp
  refine ⟨⟨g.first.one.trans hp, fun z hz => amplitudeRegular (g.first.regular z hz) ε, ?_⟩, ?_, ?_⟩
  · intro z hz
    have h := g.first.bounds z hz
    have hr := g.first.regular z hz
    refine ⟨⟨h.normal.trans hp, ?_, h.slope.trans hp, ?_,
      fun i => (h.shift i).trans hp, fun i => (h.transverse i).trans hp⟩,
      h.dM.trans hp, fun i => (h.dC i).trans hp, h.dV.trans hp, ?_, h.dJ.trans hp⟩
    · rw [sigma_fixed_aux, abs_mul, abs_inv, abs_of_pos he, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h.speed (inv_nonneg.mpr he.le)
    · change ‖ε • (e.coeff z).R‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
      exact shrink h.polar
    · rw [hRt, fderiv_const_smul (hr.smooth.R.differentiableAt (by simp))]
      have hh := norm_smul ε (fderiv ℝ (fun z => (e.coeff z).R) z)
      rw [Real.norm_eq_abs, abs_of_pos he] at hh
      exact (congrArg (· * D) hh).le.trans (by rw [mul_assoc]; exact shrink h.dR)
  · intro z hz
    simp_rw [show ∀ i : Fin 2, ((amplitudeSymbols e ε).coeff z).Ri i =
      ε • (e.coeff z).Ri i from fun i => congrFun (hRi i) z,
      norm_smul, Real.norm_eq_abs, abs_of_pos he, ← Finset.mul_sum]
    exact shrink (g.slopes z hz)
  · intro z hz
    have hr := g.first.regular z hz
    have hd (i : Fin 2) : fderiv ℝ (fun w : Q => ((amplitudeSymbols e ε).coeff w).Ri i) z =
        ε • fderiv ℝ (fun w : Q => (e.coeff w).Ri i) z := by
      rw [hRi i, fderiv_const_smul ((hr.smooth.Ri i).differentiableAt (by simp))]
    have hh (i : Fin 2) :
        ‖fderiv ℝ (fun w : Q => ((amplitudeSymbols e ε).coeff w).Ri i) z‖ * D =
          ε * (‖fderiv ℝ (fun w : Q => (e.coeff w).Ri i) z‖ * D) := by
      rw [hd i]
      have hnorm := norm_smul ε (fderiv ℝ (fun w : Q => (e.coeff w).Ri i) z)
      rw [Real.norm_eq_abs, abs_of_pos he] at hnorm
      exact (congrArg (· * D) hnorm).trans (mul_assoc _ _ _)
    simp_rw [hh, ← Finset.mul_sum]
    exact shrink (g.changes z hz)


private theorem norm_real_smul {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : ℝ) (ha : 0 ≤ a) (v : Y) : ‖a • v‖ = a * ‖v‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

private theorem derivativeNorm_real_smul {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X → Y} {z : X} (hf : DifferentiableAt ℝ f z)
    (a : ℝ) (ha : 0 ≤ a) :
    StripNorm.derivativeNorm (fun x => a • f x) z =
      a * StripNorm.derivativeNorm f z := by
  unfold StripNorm.derivativeNorm
  rw [fderiv_const_smul hf]
  exact norm_real_smul (Y := X →L[ℝ] Y) a ha (fderiv ℝ f z)

theorem geo_form_cost_scaled {e : Normal.Symbols (Fin 2) E} {A : Q → LocalEnergy.Form E} {K : Set Q} {D P F ε : ℝ}
    (g : Cusp.StripNorm.GeoFormCost e A K D P F)
    (hD : 0 ≤ D) (he : 0 < ε) (hu : ε ≤ 1) :
    Cusp.StripNorm.GeoFormCost (amplitudeSymbols e ε) A K D (P/ε) (F/ε^4) := by
  classical
  let a : ℝ := ε⁻¹
  have ha : 1 ≤ a := (one_le_inv₀ he).mpr hu
  have hapos : 0 < a := zero_lt_one.trans_le ha
  have hr : P/ε = a*P := by simp [a, div_eq_inv_mul]
  have hp : 0 ≤ P := g.nonneg
  have hfactor : GeoBounds.factor (a*P) * (a*P) ≤ a^3 * (GeoBounds.factor P * P) := by
    unfold GeoBounds.factor
    have hx : P^2 * a^2 ≤ P^2 * a^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by decide)) (sq_nonneg _)
    nlinarith only [hx]
  let l : Cusp.Column.Dir (Fin 2) → ℝ := fun ν => if ν = .a then a else 1
  have hl0 (ν) : 0 ≤ l ν := by dsimp [l]; split <;> positivity
  have hl (ν) : l ν ≤ a := by dsimp [l]; split <;> (first | exact le_rfl | exact ha)
  have hreg (ν : Cusp.Column.Dir (Fin 2)) :
      Cusp.StripNorm.geoRegular (amplitudeSymbols e ε) A ν =
        fun z => l ν • Cusp.StripNorm.geoRegular e A ν z := by
    funext z
    cases ν with
    | t => simp [l, Cusp.StripNorm.geoRegular, GeoFlux.regular]
    | a => simp [l, a, Cusp.StripNorm.geoRegular, GeoFlux.regular, sigma_fixed_aux, smul_smul]
    | y i => simp [l, Cusp.StripNorm.geoRegular, GeoFlux.regular] <;> rfl
  have hn : Cusp.StripNorm.geoNormal (amplitudeSymbols e ε) A = Cusp.StripNorm.geoNormal e A := rfl
  refine ⟨div_nonneg hp he.le, fun z hz => amplitudeRegular (g.regular z hz) ε,
    g.metric, ?_⟩
  intro z hz
  let Y (ν : Cusp.Column.Dir (Fin 2)) :=
    Cusp.StripNorm.derivativeNorm (Cusp.StripNorm.geoRegular e A ν) z * D +
      2 * ‖Cusp.StripNorm.geoRegular e A ν z‖
  let Z := Cusp.StripNorm.derivativeNorm (Cusp.StripNorm.geoNormal e A) z * D +
      3 * ‖Cusp.StripNorm.geoNormal e A z‖
  have hY (ν) : 0 ≤ Y ν := by unfold Y Cusp.StripNorm.derivativeNorm; positivity
  have hZ : 0 ≤ Z := by unfold Z Cusp.StripNorm.derivativeNorm; positivity
  have hYeq (ν : Cusp.Column.Dir (Fin 2)) :
      Cusp.StripNorm.derivativeNorm (Cusp.StripNorm.geoRegular (amplitudeSymbols e ε) A ν) z * D +
        2 * ‖Cusp.StripNorm.geoRegular (amplitudeSymbols e ε) A ν z‖ = l ν * Y ν := by
    rw [hreg]
    unfold Y
    have hd := (StripNorm.geoRegular_smooth (g.regular z hz) (g.metric z hz) ν).differentiableAt le_rfl
    rw [derivativeNorm_real_smul hd (l ν) (hl0 ν)]
    rw [show ‖(fun z => l ν • Cusp.StripNorm.geoRegular e A ν z) z‖ =
      l ν * ‖Cusp.StripNorm.geoRegular e A ν z‖ from norm_real_smul (Y := GeoBounds.Form E) (l ν) (hl0 ν) (Cusp.StripNorm.geoRegular e A ν z)]
    ring
  have hA (ν : Cusp.Column.Dir (Fin 2)) :
      (Cusp.StripNorm.derivativeNorm (Cusp.StripNorm.geoRegular (amplitudeSymbols e ε) A ν) z * D +
        2 * ‖Cusp.StripNorm.geoRegular (amplitudeSymbols e ε) A ν z‖) *
        GeoBounds.factor (P/ε) * (P/ε) ≤
        a^4 * (Y ν * GeoBounds.factor P * P) := by
    rw [hYeq, hr, mul_assoc]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right (hl ν) (hY ν)) hfactor
      (by unfold GeoBounds.factor; positivity) (mul_nonneg hapos.le (hY ν))).trans_eq ?_
    ring
  have hNorm : (Cusp.StripNorm.derivativeNorm (Cusp.StripNorm.geoNormal (amplitudeSymbols e ε) A) z * D +
        3 * ‖Cusp.StripNorm.geoNormal (amplitudeSymbols e ε) A z‖) * (P/ε)^2 ≤
        a^4 * (Z * P^2) := by
    rw [hn, hr]
    change Z * (a*P)^2 ≤ _
    rw [mul_pow]
    have h : a^2 ≤ a^4 := pow_le_pow_right₀ ha (by decide)
    calc
      _ = a^2 * (Z*P^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (mul_nonneg hZ (sq_nonneg P))
  have hsum := add_le_add (add_le_add (add_le_add (hA .t) (hA .a))
        (Finset.sum_le_sum (s := Finset.univ) fun i _ => hA (.y i))) hNorm
  simp only [← Finset.mul_sum, ← mul_add] at hsum
  change Cusp.StripNorm.geoFormMajor (amplitudeSymbols e ε) A D (P/ε) z ≤
    a^4 * Cusp.StripNorm.geoFormMajor e A D P z at hsum
  refine hsum.trans ((mul_le_mul_of_nonneg_left (g.bound z hz) (pow_nonneg hapos.le _)).trans_eq ?_)
  simp [a,div_eq_inv_mul,inv_pow]

end Cusp.ValueRate
end

#print axioms Cusp.ValueRate.geo_range_scaled
#print axioms Cusp.ValueRate.geo_form_cost_scaled
