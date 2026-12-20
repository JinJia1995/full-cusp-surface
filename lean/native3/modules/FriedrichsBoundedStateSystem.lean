import FriedrichsSymmetricExtension
import FriedrichsMetricBounds

namespace Cusp.LocalConstruction
open Set Metric
open scoped ContDiff NNReal

section DerivativeBounds
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem compact_contDiff_derivatives_bounded {a : E → F}
    (h : ContDiff ℝ ∞ a) (hc : HasCompactSupport a) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ m a x‖ ≤ C := by
  let u := iteratedFDeriv ℝ m a
  have hu : Continuous u := (contDiff_infty.mp h m).continuous_iteratedFDeriv le_rfl
  have huc : HasCompactSupport u := hc.iteratedFDeriv m
  obtain ⟨C, hC⟩ := huc.bddAbove_image hu.norm.continuousOn
  refine ⟨⟨max C 0, le_max_right _ _⟩, fun x => ?_⟩
  change ‖u x‖ ≤ max C 0
  by_cases hx : x ∈ tsupport u
  · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
  · rw [image_eq_zero_of_nmem_tsupport hx, norm_zero]
    exact le_max_right _ _

end DerivativeBounds

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {A : E → E →L[ℝ] E} {D : Fin n → E → E →L[ℝ] E}
  {B : E → Cusp.LocalEnergy.Form E} {Ω : Set E}

/-- All state-space bounds needed for the approximate equations can be
global, without imposing any extra structural assumption on the physical
system. The extension is the original system on a neighborhood of H. -/
theorem bounded_symmetric_system_extension (sys : Cusp.Branch.Symmetric A D B Ω)
    {H : Set E} (hH : IsCompact H) (hHΩ : H ⊆ Ω) :
    ∃ (δ : ℝ), 0 < δ ∧ ∃ (A' : E → E →L[ℝ] E) (D' : Fin n → E → E →L[ℝ] E)
      (B' : E → Cusp.LocalEnergy.Form E),
      Cusp.Branch.Symmetric A' D' B' univ ∧
      EqOn A' A (thickening δ H) ∧ (∀ j, EqOn (D' j) (D j) (thickening δ H)) ∧
      EqOn B' B (thickening δ H) ∧
      (∃ L : ℝ≥0, LipschitzWith L A') ∧
      (∀ j, ∃ L : ℝ≥0, LipschitzWith L (D' j)) ∧
      (∀ m : ℕ, ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ m A' x‖ ≤ C) ∧
      (∀ j (m : ℕ), ∃ C : ℝ≥0, ∀ x, ‖iteratedFDeriv ℝ m (D' j) x‖ ≤ C) ∧
      (∃ (c : ℝ) (L K : ℝ≥0), 0 < c ∧ LipschitzWith L B' ∧
        (∀ x, ‖B' x‖ ≤ K) ∧ ∀ x v, c * ‖v‖^2 ≤ B' x v v) := by
  obtain ⟨δ, hδ, A', D', B', hsys, hA, hD, hB, hcA, hcD, hcB⟩ :=
    symmetric_system_extension sys hH hHΩ
  have smA : ContDiff ℝ ∞ A' := contDiff_iff_contDiffAt.mpr fun x =>
    hsys.longitudinal x (mem_univ x)
  have smD (j) : ContDiff ℝ ∞ (D' j) := contDiff_iff_contDiffAt.mpr fun x =>
    hsys.transverse j x (mem_univ x)
  have smB : ContDiff ℝ 1 B' := contDiff_iff_contDiffAt.mpr fun x =>
    hsys.metric x (mem_univ x)
  obtain ⟨LA, _, hLA, _⟩ := cutoff_lipschitz_and_bounded (smA.of_le (by simp)) hcA
  refine ⟨δ, hδ, A', D', B', hsys, hA, hD, hB, ⟨LA, hLA⟩, ?_,
    compact_contDiff_derivatives_bounded smA hcA,
    fun j => compact_contDiff_derivatives_bounded (smD j) (hcD j),
    compact_metric_bounds B' smB (fun x => hsys.positive x (mem_univ x)) hcB⟩
  intro j
  obtain ⟨L, _, hL, _⟩ := cutoff_lipschitz_and_bounded ((smD j).of_le (by simp)) (hcD j)
  exact ⟨L, hL⟩

end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.bounded_symmetric_system_extension
