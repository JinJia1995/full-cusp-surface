import MHDFourCusp.TiltedMovingSoftGrowth

/-!
# Charging the preceding layer once

A restored derivative may use the previous layer. It therefore
appears as a known additive right-hand side. Its entire contribution
can be bounded by one copy of the old uniform energy bound.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
open Cusp Set Topology Filter

theorem additive_budget {a κ G R : ℝ}
    (ha : 0 < a) (hk : 0 < κ) (hG : 0 ≤ G) (hR : 0 ≤ R) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {μ E : ℝ → ℝ} {s t B : ℝ},
      Time.Clock μ s t (κ*ε) → μ s ≤ R*ε^51 → 0 ≤ B →
      ContinuousOn E (Icc s t) →
      (∀ y ∈ Ico s t, ∃ v, HasDerivWithinAt E v (Ici y) y ∧
        v ≤ (G/ε^4) * rate a (μ s) (μ y) * B) →
      E t ≤ E s + B := by
  let K := G/(κ*(a/20))*R^((1:ℝ)/10)
  have small : ∀ᶠ ε in 𝓝 (0:ℝ), K*ε^((1:ℝ)/10) < 1 :=
    (show ContinuousAt (fun ε : ℝ => K*ε^((1:ℝ)/10)) 0 from
      continuousAt_const.mul (continuousAt_id.rpow_const (Or.inr (by norm_num)))).eventually_lt
      continuousAt_const (by simp [Real.zero_rpow (by norm_num : (1:ℝ)/10 ≠ 0)])
  filter_upwards [self_mem_nhdsWithin,small.filter_mono nhdsWithin_le_nhds] with ε he fee
  change 0 < ε at he
  intro μ E s t B clock cap hB cont step
  have pos := clock.pos s (left_mem_Icc.mpr clock.ordered)
  have hit := additive clock ha (by positivity : 0 ≤ (G/ε^4)*B) cont (by
    intro y hy
    obtain ⟨v,dv,bound⟩ := step _ hy
    exact ⟨v,dv,bound.trans_eq (by ring)⟩)
  have price := (gain ha hk hG hR he pos.le cap).trans fee.le
  have aux := hit.trans (le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right price hB))
  rw [one_mul] at aux
  exact (sub_le_iff_le_add'.mp aux)

#print axioms additive_budget
end MHDFourCusp.MHD.PressureWord.Top.Joint.Higher
end

