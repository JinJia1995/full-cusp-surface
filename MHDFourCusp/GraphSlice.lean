import MHDFourCusp.NativeStep
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# A uniform initial energy for longitudinal data

The native evolution estimates the sum over all spatial words on a
three-dimensional cylinder. For a trace depending only on x, contraction
with each coordinate direction has norm at most one. Thus only the
ordinary derivatives of the trace enter the bound. The constant depends
on the slab width and derivative bound, before the trace is chosen.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.GraphSlice
open Cusp Cusp.Cartesian Cusp.StripNorm Cusp.Chain Cusp.Entry
open Filter MeasureTheory Set
open scoped ContDiff Topology

open MHDFourCusp.Cauchy.Native (ax)
local notation "L" => Cartesian.longitudinal 2
local notation "vol" => Cauchy.Native.volume
private abbrev Cylinder := ℝ × Icc (lower 1) (upper 1 Cauchy.Native.period)

private theorem coord_le (i : Index 2) : ‖L (e i)‖ ≤ 1 := by
  by_cases hi : some (0 : Fin 3) = i
  · subst i
    simp [Cartesian.longitudinal,e]
  · simp [Cartesian.longitudinal,e,Pi.single_apply,hi]

/-- Each spatial word is bounded by the ordinary derivative of the same order. -/
theorem word_le {g : ℝ → State} (hg : ContDiff ℝ ∞ g) (α : List (Index 2)) (z : Space 2) :
    ‖mixed e α (g ∘ L) z‖ ≤ ‖iteratedDeriv α.length g (L z)‖ := by
  rw [mixed_slots e α (hg.comp (L).contDiff),
    (L).iteratedFDeriv_comp_right (contDiff_infty.mp hg α.length) z le_rfl,
    ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  change ‖iteratedFDeriv ℝ α.length g (L z) (fun j => L (e (slots α j)))‖ ≤ _
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one
      (fun _ _ => norm_nonneg _) (fun _ _ => coord_le _)))

private theorem word_const (c : State) (α : List (Index 2)) (z : Space 2) :
    ‖mixed e α (fun _ => c) z‖ ≤ ‖c‖ := by
  induction α generalizing c with
  | nil => exact le_rfl
  | cons i α ih =>
    have eq : Cusp.Chain.directional e i (fun _ => c) = fun _ => (0 : State) := by
      funext x
      simp [Cusp.Chain.directional]
    rw [mixed_cons,eq]
    exact (ih 0).trans (by simp)

private def slab (D : ℝ) : Set Cylinder := Icc (-D) D ×ˢ univ

private theorem compact_slab (D : ℝ) : IsCompact (slab D) :=
  isCompact_Icc.prod isCompact_univ

private def density (g : ℝ → State) (N : ℕ) (z : Cylinder) : ℝ :=
  spatialDensity e none N (g ∘ L) (fun _ => rest) (ax.cylinder 0 z)

private def pointBound (N : ℕ) (M : ℝ) : ℝ :=
  ((Cell.spatialWords (none : Index 2) (N+1)).card : ℝ) * (M + ‖rest‖)^2

variable {g : ℝ → State} {D M : ℝ}

private theorem density_le (N : ℕ) (hg : ContDiff ℝ ∞ g)
    (hM : ∀ k : ℕ, k ≤ N+1 → ∀ x, ‖iteratedDeriv k g x‖ ≤ M) (z : Cylinder) :
    ‖density g N z‖ ≤ pointBound N M := by
  unfold density pointBound
  rw [Real.norm_eq_abs,abs_of_nonneg (spatialDensity_nonneg ..),← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro α hα
  refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) 2
  · exact (word_le hg α _).trans (hM _ (Cell.mem_spatialWords.mp hα).1 _)
  · exact word_const rest α _

private theorem density_outside (N : ℕ) (htail : ∀ x, D ≤ |x| → g x = rest)
    (z : Cylinder) (hz : z ∉ slab D) : density g N z = 0 := by
  have hout : D < |L (ax.cylinder 0 z)| := by
    rw [(ax.cylinder_coord 0 z).2]
    exact lt_of_not_ge fun h => hz ⟨abs_le.mp h,mem_univ _⟩
  have h : g ∘ L =ᶠ[𝓝 (ax.cylinder 0 z)] fun _ => rest := by
    filter_upwards [(isOpen_lt continuous_const (L).continuous.abs).eventually_mem hout] with w hw
    exact htail _ (le_of_lt hw)
  apply Finset.sum_eq_zero
  intro α _
  rw [(Cusp.Germ.mixed_eventuallyEq e α h).eq_of_nhds,sub_self,norm_zero]
  norm_num

private theorem density_continuous (N : ℕ) (hg : ContDiff ℝ ∞ g) : Continuous (density g N) := by
  have hc : Continuous (ax.cylinder 0) :=
    ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
  apply continuous_finset_sum
  intro α _
  have h₁ := Cusp.Embedding.mixed_smooth e α (hg.comp (L).contDiff)
  have h₂ : ContDiff ℝ ∞ (mixed e α (fun _ : Space 2 => rest)) :=
    Cusp.Embedding.mixed_smooth e α contDiff_const
  exact ((h₁.continuous.comp hc).sub (h₂.continuous.comp hc)).norm.pow 2

private theorem energy (N : ℕ) (hg : ContDiff ℝ ∞ g)
    (htail : ∀ x, D ≤ |x| → g x = rest)
    (hM : ∀ k : ℕ, k ≤ N+1 → ∀ x, ‖iteratedDeriv k g x‖ ≤ M) :
    Integrable (density g N) vol ∧
    (∫ z, density g N z ∂vol) ≤ pointBound N M * (vol).real (slab D) := by
  have outside := density_outside N htail
  have hk := compact_slab D
  refine ⟨(density_continuous N hg).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hk outside),?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero outside]
  exact (le_abs_self _).trans (by
    rw [← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const hk.measure_lt_top (fun z _ => density_le N hg hM z))

/-- The native three-dimensional estimate uses derivatives through order
2 * sob 3 + 2 = 6. The energy budget works for all the profiles at once. -/
theorem uniform (D M : ℝ) (H : Set State) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ g : ℝ → State, ContDiff ℝ ∞ g →
      (∀ x, D ≤ |x| → g x = rest) → (∀ x, g x ∈ H) →
      (∀ k : ℕ, k ≤ 6 → ∀ x, ‖iteratedDeriv k g x‖ ≤ M) →
      SliceBound ax vol (fun _ => rest) H (g ∘ L) 0 B := by
  let N := 2 * Weights.sob (2 + 1) + 1
  have h : 0 ≤ pointBound N M := by unfold pointBound; positivity
  refine ⟨pointBound N M * (vol).real (slab D),mul_nonneg h measureReal_nonneg,?_⟩
  intro g hg htail hH hM
  exact ⟨fun _ => hH _,energy N hg htail hM⟩

end MHDFourCusp.MHD.GraphSlice
end
