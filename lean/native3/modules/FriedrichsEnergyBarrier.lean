import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

namespace Cusp.LocalConstruction
open Set

/-- A derivative bound is only needed below the barrier. The estimate
applies up to any time in the interval on which the trajectory exists. -/
theorem energy_lt_barrier_of_hasDerivAt
    (E E' : ℝ → ℝ) {s t B M : ℝ} (hst : s ≤ t) (hM : 0 ≤ M)
    (hd : ∀ x ∈ Icc s t, HasDerivAt E (E' x) x)
    (hb : ∀ x ∈ Icc s t, E x < B → ‖E' x‖ ≤ M)
    (hsmall : E s + M * (t - s) < B) :
    ∀ x ∈ Icc s t, E x < B := by
  have hc : ContinuousOn E (Icc s t) :=
    fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hs : E s < B := (le_add_of_nonneg_right
    (mul_nonneg hM (sub_nonneg.mpr hst))).trans_lt hsmall
  intro x hx
  by_contra! hxB
  let S := Icc s t ∩ E ⁻¹' Ici B
  have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨y,hy,hymin⟩ := hSc.exists_isMinOn ⟨x, hx, hxB⟩ continuous_id.continuousOn
  have hleft (z : ℝ) (hz : z ∈ Ico s y) : E z < B := by
    by_contra! hzB
    exact (not_le_of_gt hz.2) (hymin (show z ∈ S from ⟨⟨hz.1, hz.2.le.trans hy.1.2⟩, hzB⟩))
  have hseg (z : ℝ) (hz : z ∈ Icc s y) : z ∈ Icc s t := ⟨hz.1,hz.2.trans hy.1.2⟩
  have hinc := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun z hz => (hd z (hseg z hz)).hasDerivWithinAt)
    (fun z hz => hb z (hseg z ⟨hz.1,hz.2.le⟩) (hleft z hz)) y ⟨hy.1.1,le_rfl⟩
  have hle : E y ≤ E s + M * (t - s) := by
    have h₁ := (le_abs_self (E y - E s)).trans (by simpa only [Real.norm_eq_abs] using hinc)
    have h₂ := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.1.2 s) hM
    linarith
  exact (not_le_of_gt (hle.trans_lt hsmall)) hy.2

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.energy_lt_barrier_of_hasDerivAt
