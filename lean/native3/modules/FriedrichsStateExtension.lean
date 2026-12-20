import FriedrichsStateCutoff
import BranchSystem

namespace Cusp.LocalConstruction
open Set Filter Metric
open scoped ContDiff Topology NNReal InnerProductSpace
noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Multiplication by a scalar cutoff whose closed support lies inside the
domain of smoothness. No regularity of the original function is required
outside that domain. -/
theorem contDiff_state_smul {m : WithTop ℕ∞} {Ω : Set E}
    {χ : E → ℝ} (hχ : ContDiff ℝ m χ) (hΩ : tsupport χ ⊆ Ω)
    {a : E → F} (ha : ∀ x ∈ Ω, ContDiffAt ℝ m a x) :
    ContDiff ℝ m (fun x => χ x • a x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport χ
  · exact hχ.contDiffAt.smul (ha x (hΩ hx))
  · apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    rw [image_eq_zero_of_nmem_tsupport hy, zero_smul]

omit [NormedSpace ℝ E] in
theorem tsupport_state_smul {χ : E → ℝ} (a : E → F) :
    tsupport (fun x => χ x • a x) ⊆ tsupport χ := by
  apply closure_mono
  intro x hx
  exact fun h => hx (by change χ x • a x = 0; simp [h])

theorem cutoff_lipschitz_and_bounded {a : E → F}
    (h : ContDiff ℝ 1 a) (hc : HasCompactSupport a) :
    ∃ (L K : ℝ≥0), LipschitzWith L a ∧ ∀ x, ‖a x‖ ≤ K := by
  obtain ⟨d, hd⟩ := hc.bddAbove_image
    ((h.continuous_fderiv le_rfl).norm.continuousOn)
  obtain ⟨k, hk⟩ := hc.bddAbove_image h.continuous.norm.continuousOn
  let L : ℝ≥0 := ⟨max d 0, le_max_right _ _⟩
  let K : ℝ≥0 := ⟨max k 0, le_max_right _ _⟩
  refine ⟨L, K, lipschitzWith_of_nnnorm_fderiv_le (h.differentiable le_rfl) ?_, ?_⟩
  · intro x
    change ‖fderiv ℝ a x‖ ≤ max d 0
    by_cases hx : x ∈ tsupport a
    · exact ((hd) ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [fderiv_of_not_mem_tsupport (𝕜 := ℝ) hx, norm_zero]
      exact le_max_right _ _
  · intro x
    change ‖a x‖ ≤ max k 0
    by_cases hx : x ∈ tsupport a
    · exact ((hk) ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]
      exact le_max_right _ _

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.contDiff_state_smul
#print axioms Cusp.LocalConstruction.cutoff_lipschitz_and_bounded
