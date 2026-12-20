import AxialDilation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Convergence under longitudinal dilation on a compact set

The dilation parameters together with their limit form a compact set.
Its product with the original cell has a compact image containing both
the cell and every dilated copy. A continuous field is bounded on this
single image, which gives an integrable bound for the squared differences
on the original cell.
-/
namespace Cusp.Cartesian
open Strip Set Filter MeasureTheory
open scoped Topology

variable {n : ℕ}

theorem axial_joint (P : ℝ) :
    Continuous (fun z : ℝ × Point n => axial P z.1 z.2) := by
  apply continuous_pi
  intro j
  by_cases hj : j = 0
  · simp only [axial,if_pos hj]
    exact continuous_const.add (continuous_fst.mul
      (((continuous_apply (0 : Fin (n+1))).comp continuous_snd).sub continuous_const))
  · simp only [axial,if_neg hj]
    exact (continuous_apply j).comp continuous_snd

theorem axial_at_one (P : ℝ) (x : Point n) : axial P 1 x = x := by
  funext j
  by_cases hj : j = 0
  · subst j
    rw [axial_zero,one_mul,add_sub_cancel]
  · exact if_neg hj

theorem axial_compact_all (P : ℝ) (c : ℕ → ℝ) (lim : Tendsto c atTop (𝓝 1))
    (K : Set (Point n)) (hK : IsCompact K) :
    ∃ H : Set (Point n), IsCompact H ∧ K ⊆ H ∧ ∀ i, MapsTo (axial P (c i)) K H := by
  refine ⟨_,(lim.isCompact_insert_range.prod hK).image (axial_joint P),?_,?_⟩
  · exact fun x hx => ⟨(1,x),⟨mem_insert _ _,hx⟩,axial_at_one P x⟩
  · exact fun i x hx => ⟨(c i,x),⟨mem_insert_of_mem _ (mem_range_self i),hx⟩,rfl⟩

theorem axial_compact (P : ℝ) (c : ℕ → ℝ) (lim : Tendsto c atTop (𝓝 1))
    (K : Set (Point n)) (hK : IsCompact K) :
    ∃ H : Set (Point n), IsCompact H ∧ K ⊆ H ∧ ∀ᶠ i in atTop, MapsTo (axial P (c i)) K H := by
  obtain ⟨H,compact,sub,inside⟩ := axial_compact_all P c lim K hK
  exact ⟨H,compact,sub,Eventually.of_forall inside⟩

theorem axial_fixed {E : Type*} [NormedAddCommGroup E]
    (P : ℝ) (c : ℕ → ℝ) (lim : Tendsto c atTop (𝓝 1))
    (u : Point n → E) (hu : Continuous u) (K : Set (Point n)) (hK : IsCompact K) :
    Tendsto (fun i => ∫ x in K, ‖u (axial P (c i) x) - u x‖^2) atTop (𝓝 0) := by
  obtain ⟨H,compact,sub,inside⟩ := axial_compact_all P c lim K hK
  obtain ⟨B,bound⟩ := compact.exists_bound_of_continuousOn hu.continuousOn
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_ne_top
  let F := fun i x => ‖u (axial P (c i) x) - u x‖^2
  have cont (i) : Continuous (F i) :=
    ((hu.comp (axial_smooth n P (c i)).continuous).sub hu).norm.pow 2
  have major (i) : ∀ᵐ x ∂volume.restrict K, ‖F i x‖ ≤ (B+B)^2 := by
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F i x from sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
      (add_le_add (bound _ (inside i hx)) (bound _ (sub hx)))) 2
  have point (x : Point n) : Tendsto (fun i => F i x) atTop (𝓝 0) := by
    have shift : Tendsto (fun i => axial P (c i) x) atTop (𝓝 (axial P 1 x)) :=
      ((axial_joint P).tendsto (1,x)).comp (lim.prodMk_nhds tendsto_const_nhds)
    rw [axial_at_one] at shift
    have conv := ((hu.tendsto x).comp shift).sub (tendsto_const_nhds (x := u x))
    simpa [Function.comp_def,F] using (conv.norm.pow 2)
  have result := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
    (F := F) (f := fun _ => (0 : ℝ)) (fun _ => (B+B)^2)
    (fun i => (cont i).aestronglyMeasurable) (integrable_const _) major (Eventually.of_forall point)
  rw [integral_zero] at result
  exact result

end Cusp.Cartesian
