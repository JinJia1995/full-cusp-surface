import Cell
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Averaging a ray estimate over the fixed spatial cell

The bound on the spatial integral is needed only at positive times.
The endpoint at zero can be discarded before interchanging the integrals.
-/
namespace Cusp.Cell
open Strip MeasureTheory Set

variable {n : ℕ} {a b : Point n} {A R P : ℝ}

theorem cell_mass_pos (ha : ∀ i, a i < b i) : 0 < (cellVolume a b).real univ := by
  rw [measureReal_def, cellVolume, (MeasurableEmbedding.subtype_coe measurableSet_Icc).comap_apply,
    image_univ, Subtype.range_coe, Real.volume_Icc_pi_toReal (show a ≤ b from fun i => (ha i).le)]
  exact Finset.prod_pos fun i _ => sub_pos.mpr (ha i)

/-- Integrate the pointwise estimate in the second variable. Fubini's
theorem puts the integral controlled by the hypothesis on the inside. -/
theorem ray_average (ha : ∀ i, a i < b i) (F : ℝ → Icc a b → ℝ)
    (hF : Continuous (Function.uncurry F))
    (hbound : ∀ t ∈ Ioc (0:ℝ) 1, (∫ y, F t y ∂cellVolume a b) ≤ R)
    (hpoint : ∀ y, A ≤ P * F 1 y + ∫ t in (0:ℝ)..1, F t y)
    (hP : 0 ≤ P) : A ≤ (P+1) * R / (cellVolume a b).real univ := by
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (cellVolume a b)) := by
    rw [Measure.restrict_prod_eq_prod_univ]
    have hc : IntegrableOn (Function.uncurry F) (Icc (0:ℝ) 1 ×ˢ univ)
        (volume.prod (cellVolume a b)) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
    exact hc.mono_set (Set.prod_mono Ioc_subset_Icc_self Subset.rfl)
  have ht : Integrable (F 1) (cellVolume a b) :=
    Spatial.integrable_slice _ (hF.comp (continuous_const.prodMk continuous_id))
  have hb : (∫ t in Ioc (0:ℝ) 1, ∫ y, F t y ∂cellVolume a b) ≤ R := by
    calc
      _ ≤ ∫ _ in Ioc (0:ℝ) 1, R :=
        setIntegral_mono_on hi.integral_prod_left (integrable_const R) measurableSet_Ioc hbound
      _ = R := by rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_const]
                  simp
  have hpt (y : Icc a b) : A ≤ P * F 1 y + ∫ t in Ioc (0:ℝ) 1, F t y := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using hpoint y
  have h := integral_mono (integrable_const A)
    ((ht.const_mul P).add hi.integral_prod_right) hpt
  rw [integral_const, smul_eq_mul, integral_add' (ht.const_mul P) hi.integral_prod_right,
    integral_const_mul] at h
  rw [integral_integral_swap hi] at hb
  apply (le_div_iff₀ (cell_mass_pos ha)).mpr
  rw [mul_comm A, add_mul, one_mul]
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (hbound 1 ⟨zero_lt_one,le_rfl⟩) hP) hb)

end Cusp.Cell
