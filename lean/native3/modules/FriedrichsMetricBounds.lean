import FriedrichsStateExtension
import FriedrichsEuclideanForm

namespace Cusp.LocalConstruction
open Set Metric
open scoped ContDiff NNReal InnerProductSpace
set_option maxHeartbeats 1000000
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Positive forms that are Euclidean away from a compact set have a
uniform quadratic lower bound and a global Lipschitz bound. -/
theorem compact_metric_bounds (B : E → Cusp.LocalEnergy.Form E)
    (hB : ContDiff ℝ 1 B)
    (hp : ∀ x v, v ≠ 0 → 0 < B x v v)
    (hc : HasCompactSupport (fun x => B x - euclideanStateForm E)) :
    ∃ (c : ℝ) (L K : ℝ≥0), 0 < c ∧ LipschitzWith L B ∧
      (∀ x, ‖B x‖ ≤ K) ∧ ∀ x v, c * ‖v‖^2 ≤ B x v v := by
  let M : Cusp.LocalEnergy.Form E := euclideanStateForm E
  let S := tsupport (fun x => B x - M)
  have hS : IsCompact S := hc
  have hG : Continuous (fun z : E × E => B z.1 z.2 z.2) :=
    ((hB.continuous.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have hK := hS.prod (isCompact_sphere (0 : E) (1 : ℝ))
  have h₁ : ∀ z ∈ S ×ˢ sphere (0 : E) (1 : ℝ), 0 < B z.1 z.2 z.2 := by
    intro z hz
    apply hp z.1 z.2
    intro he
    have hu : ‖z.2‖ = 1 := by simpa only [mem_sphere, dist_zero_right] using hz.2
    simp [he] at hu
  obtain ⟨d, hd, hmin⟩ := hK.exists_forall_le' hG.continuousOn h₁
  obtain ⟨L, K, hL, hbound⟩ := cutoff_lipschitz_and_bounded (hB.sub contDiff_const) hc
  let Mnorm : ℝ≥0 := ‖M‖₊
  refine ⟨min d 1, L, K+Mnorm, lt_min hd zero_lt_one, ?_, ?_, ?_⟩
  · apply (lipschitzWith_iff_norm_sub_le (f := B)).mpr
    intro x y
    have hl := (lipschitzWith_iff_norm_sub_le (f := fun y => B y - M)).mp hL x y
    change ‖(B x - M) - (B y - M)‖ ≤ _ at hl
    rwa [sub_sub_sub_cancel_right] at hl
  · intro x
    change ‖B x‖ ≤ (K : ℝ) + ‖M‖
    calc
      ‖B x‖ = ‖(B x - M) + M‖ := by rw [sub_add_cancel]
      _ ≤ ‖B x - M‖ + ‖M‖ := norm_add_le (B x - M) M
      _ ≤ _ := add_le_add_right (hbound x) _
  · intro x v
    by_cases hx : x ∈ S
    · by_cases hv : v = 0
      · simp [hv]
      have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hz : ‖v‖⁻¹ • v ∈ sphere (0 : E) (1 : ℝ) := by
        rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hnv), inv_mul_cancel₀ hnv.ne']
      have h := (min_le_left d 1).trans (hmin (x, ‖v‖⁻¹ • v) ⟨hx, hz⟩)
      change min d 1 ≤ B x (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) at h
      simp only [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul] at h
      calc
        _ ≤ (‖v‖⁻¹ * (‖v‖⁻¹ * B x v v)) * ‖v‖^2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = _ := by field_simp [hnv.ne', pow_two]
    · have he : B x = M := by
        have hh := image_eq_zero_of_nmem_tsupport (f := fun y => B y - M) hx
        exact sub_eq_zero.mp hh
      rw [he, show M v v = ⟪v,v⟫_ℝ from rfl, real_inner_self_eq_norm_sq]
      simpa using mul_le_mul_of_nonneg_right (min_le_right d (1 : ℝ)) (sq_nonneg ‖v‖)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compact_metric_bounds
