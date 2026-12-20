import Coefficients

/-!
# Small shifts of the normal matrix

The scalar σ vanishes on the plane H = (V,W) = 0. On a compact set,
any prescribed positive threshold for |Jσ| is therefore respected in
a uniform neighborhood of this plane. Intersecting with the resulting
closed constraint on H preserves compactness and convexity.
-/

namespace Cusp

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

namespace Frame

def small_set (K : Set (Q ι E)) (ε : ℝ) : Set (Q ι E) := K ∩ {z | ‖H ι E z‖ ≤ ε}

variable {K : Set (Q ι E)}

theorem small_set_compact (hK : IsCompact K) (ε : ℝ) : IsCompact (small_set K ε) :=
  hK.inter_right (isClosed_le (H ι E).continuous.norm continuous_const)

theorem small_set_convex (hK : Convex ℝ K) (ε : ℝ) : Convex ℝ (small_set K ε) := by
  intro p hp q hq a b ha hb hab
  refine ⟨hK hp.1 hq.1 ha hb hab, ?_⟩
  change ‖H ι E (a • p + b • q)‖ ≤ ε
  rw [map_add, map_smul, map_smul]
  calc
    _ ≤ ‖a • H ι E p‖ + ‖b • H ι E q‖ := norm_add_le _ _
    _ = a * ‖H ι E p‖ + b * ‖H ι E q‖ := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * ε + b * ε :=
      add_le_add (mul_le_mul_of_nonneg_left hp.2 ha) (mul_le_mul_of_nonneg_left hq.2 hb)
    _ = ε := by rw [← add_mul, hab, one_mul]

end Frame

namespace Normal.Symbols

open Frame

variable [DecidableEq ι] (s : Symbols ι E) {K : Set (Q ι E)}

theorem sigma_of_H_zero {z : Q ι E} (hz : H ι E z = 0) : (s.coeff z).σ = 0 := by
  rw [H_apply] at hz
  simp [coeff_σ, hz]

/-- If the closed set where |Jσ| reaches the threshold is nonempty,
its minimum value of ‖H‖ is positive. Take half this minimum so that
the smallness constraint can be imposed with a weak inequality. -/
theorem shift_small (hK : IsCompact K) (hs : ∀ z ∈ K, s.RegularAt z)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ z ∈ K, ‖H ι E z‖ ≤ ε →
      |(s.coeff z).J * (s.coeff z).σ| ≤ δ / 2 := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (z : Q ι E) := |(s.coeff z).J * (s.coeff z).σ|
  have hf : ContinuousOn f K := by
    intro z hz
    have h := (hs z hz).smooth
    exact (h.J.continuousAt.mul h.σ.continuousAt).abs.continuousWithinAt
  let bad : Set K := {z | δ / 2 ≤ f z}
  have hb : IsCompact bad := (isClosed_le continuous_const hf.restrict).isCompact
  have hc : Continuous (fun z : K => ‖H ι E z‖) :=
    ((H ι E).continuous.comp continuous_subtype_val).norm
  by_cases he : bad.Nonempty
  · obtain ⟨w, hw, hmin⟩ := hb.exists_isMinOn he hc.continuousOn
    have hp : 0 < ‖H ι E w‖ := by
      apply norm_pos_iff.mpr
      intro hz
      change δ / 2 ≤ |(s.coeff w).J * (s.coeff w).σ| at hw
      rw [s.sigma_of_H_zero hz, mul_zero, abs_zero] at hw
      exact not_le_of_gt (half_pos hδ) hw
    refine ⟨‖H ι E w‖ / 2, half_pos hp, ?_⟩
    intro z hz hsmall
    apply le_of_not_ge
    intro hlarge
    have hmem : (⟨z, hz⟩ : K) ∈ bad := hlarge
    exact not_le_of_gt (half_lt_self hp) ((hmin hmem).trans hsmall)
  · refine ⟨1, one_pos, ?_⟩
    intro z hz _
    exact le_of_not_ge fun hlarge => he ⟨⟨z, hz⟩, hlarge⟩

end Normal.Symbols
end Cusp
