import Principal

/-!
# Restricting the principal row to H = (V,W)

At a graph point the first derivatives of the actual state are fixed
multipliers. The row is a continuous linear functional of the highest
derivative of the perturbation. Keeping the H entries therefore leaves
exactly the action of the same functional on the other entries. Its
operator bound uses only first derivatives and the fixed compact set.
-/

namespace Cusp.Composition

open MeasureTheory Slice Chain
open scoped ContDiff
noncomputable section

variable {ι τ E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype τ]

/-- The differential of the source minus the coefficient differentials
multiplied by the corresponding first derivatives of the components. -/
def rowFunctional (A : τ → F → ℝ) (f : F → ℝ) (u : F) (v : τ → ℝ) : F →L[ℝ] ℝ :=
  fderiv ℝ f u - ∑ j, v j • fderiv ℝ (A j) u

theorem rowFunctional_apply (A : τ → F → ℝ) (f : F → ℝ) (u : F)
    (v : τ → ℝ) (p : F) :
    rowFunctional A f u v p =
      fderiv ℝ f u p - ∑ j, fderiv ℝ (A j) u p * v j := by
  simp only [rowFunctional, ContinuousLinearMap.sub_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, mul_comm]

variable {A : τ → F → ℝ} {f : F → ℝ} {B : ℝ}

/-- The bound precedes the choice of derivative word or graph slice. -/
theorem rowFunctional_bound {K : Set F} (hK : IsCompact K)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (hf : ContDiff ℝ ∞ f) (hB : 0 ≤ B) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ v : τ → ℝ, (∀ j, ‖v j‖ ≤ B) →
      ‖rowFunctional A f u v‖ ≤ L := by
  let cost (u : F) := ‖fderiv ℝ f u‖ + ∑ j, B * ‖fderiv ℝ (A j) u‖
  have hc : Continuous cost := by
    refine (contDiff_infty_iff_fderiv.mp hf).2.continuous.norm.add ?_
    exact continuous_finset_sum _ fun j _ =>
      continuous_const.mul (contDiff_infty_iff_fderiv.mp (hA j)).2.continuous.norm
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max L 0, le_max_right _ _, ?_⟩
  intro u hu v hv
  have hp : 0 ≤ cost u := add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun _ _ =>
    mul_nonneg hB (norm_nonneg _))
  have hl : cost u ≤ max L 0 := by
    have h := hL u hu
    rw [Real.norm_of_nonneg hp] at h
    exact h.trans (le_max_left _ _)
  refine le_trans ?_ hl
  refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro j _
  exact (norm_smul_le (v j) (fderiv ℝ (A j) u)).trans
    (mul_le_mul_of_nonneg_right (hv j) (norm_nonneg _))

/-- The map πH keeps the H components and embeds them back in F. It
acts on the argument of the differential, leaving the graph point fixed. -/
def limited (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (πH : F →L[ℝ] F)
    (q r : E → F) (x : E) :=
  rowFunctional A f (q x) (fun j => directional e (ν j) (Z j ∘ q) x)
    (πH (mixed e α (q - r) x))

theorem limited_smooth (e : ι → E) (ν : τ → ι) (α : List ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ) (hf : ContDiff ℝ ∞ f)
    (πH : F →L[ℝ] F) {q r : E → F} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    ContDiff ℝ ∞ (limited e ν α A Z f πH q r) := by
  have hp := πH.contDiff.comp (smooth e α (hq.sub hr))
  have hz (j : τ) : ContDiff ℝ ∞ (directional e (ν j) (Z j ∘ q)) :=
    (contDiff_infty_iff_fderiv.mp ((Z j).contDiff.comp hq)).2.clm_apply contDiff_const
  unfold limited
  simp only [rowFunctional_apply]
  refine (((contDiff_infty_iff_fderiv.mp hf).2.comp hq).clm_apply hp).sub ?_
  exact ContDiff.sum fun j _ =>
    (((contDiff_infty_iff_fderiv.mp (hA j)).2.comp hq).clm_apply hp).mul (hz j)

theorem limited_continuous (e : ι → E) (ν : τ → ι) (α : List ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ) (hf : ContDiff ℝ ∞ f)
    (πH : F →L[ℝ] F) {q r : E → F} (hq : ContDiff ℝ ∞ q) (hr : ContDiff ℝ ∞ r) :
    Continuous (limited e ν α A Z f πH q r) :=
  (limited_smooth e ν α hA Z hf πH hq hr).continuous

/-- The omitted part consists exactly of the differential applied to
the complementary argument. For the graph splitting these are U, J and K. -/
theorem full_sub_limited (e : ι → E) (ν : τ → ι) (α : List ι)
    (A : τ → F → ℝ) (Z : τ → F →L[ℝ] ℝ) (f : F → ℝ) (πH : F →L[ℝ] F)
    (q r : E → F) (x : E) :
    full e ν α A Z f q r x - limited e ν α A Z f πH q r x =
      rowFunctional A f (q x) (fun j => directional e (ν j) (Z j ∘ q) x)
        (mixed e α (q - r) x - πH (mixed e α (q - r) x)) := by
  rw [map_sub, limited, full, rowFunctional_apply, rowFunctional_apply]

variable {T Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [DecidableEq ι]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : ι → E} {t : ι}
  {X : T → Ω → E} {q r : T → E → F} {K : Set F} {C : ℝ} {α : List ι}

/-- An unweighted estimate for the complementary components transfers
to the discarded part of the row with the original derivative weight.
In particular this step costs no power of the minimum spacing. -/
theorem Data.restricted (h : Data m P d N e t X q r K C) (ν : τ → ι)
    (hA : ∀ j, ContDiff ℝ ∞ (A j)) (Z : τ → F →L[ℝ] ℝ) (hf : ContDiff ℝ ∞ f)
    (πH : F →L[ℝ] F) (hB : 0 ≤ B)
    (dz : ∀ j s x, ‖directional e (ν j) (Z j ∘ q s) (X s x)‖ ≤ B)
    (geo : Control m (Selection.flat P) (Slice.weight P d α.length (α.count t))
      (fun s x => mixed e α (q s - r s) (X s x) - πH (mixed e α (q s - r s) (X s x)))) :
    Control m (Selection.flat P) (Slice.weight P d α.length (α.count t))
      (fun s x => full e ν α A Z f (q s) (r s) (X s x) -
        limited e ν α A Z f πH (q s) (r s) (X s x)) := by
  obtain ⟨L,hL,hbound⟩ := rowFunctional_bound h.comp hA hf hB
  refine geo.scale hL ?_
  intro s x
  rw [full_sub_limited]
  exact (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hbound _ (h.here s x) _ (fun j => dz j s x)) (norm_nonneg _))

end
end Cusp.Composition

