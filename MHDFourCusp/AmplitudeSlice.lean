import MHDFourCusp.Rest
import FullCuspAtlas
import CartesianMeasure
import SmoothResult
import Germ
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Small transversely modulated data on the physical cylinder

A longitudinal family is constant on both tails, uniformly in its
amplitude. Modulate the amplitude in one transverse variable. For the
Friedrichs step we need smallness of finitely many spatial derivatives
on the whole cylinder. They vary continuously with the modulation size,
and the difference from the background is supported in one fixed slab.
-/

set_option autoImplicit false

namespace MHDFourCusp.AmplitudeSlice
open Cusp Cusp.Cartesian Cusp.StripNorm Cusp.FullAtlas Cusp.Chain Cusp.Entry
open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

def period (_ : Fin 2) : ℝ := 2 * Real.pi

theorem period_pos (i : Fin 2) : 0 < period i := mul_pos zero_lt_two Real.pi_pos

abbrev ax := axes zero_lt_one period period_pos
abbrev vol := cylinderVolume zero_lt_one period period_pos

def datum (F : ℝ × ℝ → MHD.State) (δ : ℝ) (z : Space 2) : MHD.State :=
  F (δ * Real.sin ((transverse z) 0), longitudinal 2 z)

variable {F : ℝ × ℝ → MHD.State} {D ρ : ℝ}

theorem datum_zero (hzero : ∀ x, F (0,x) = MHD.rest) :
    datum F 0 = fun _ => MHD.rest := by
  funext z
  simp only [datum, zero_mul, hzero]

theorem datum_joint (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (Function.uncurry (datum F)) := by
  have hy : ContDiff ℝ ∞ (fun z : ℝ × Space 2 => (transverse z.2) 0) :=
    (contDiff_apply ℝ ℝ (some (Fin.succ (0 : Fin 2)))).comp contDiff_snd
  exact hF.comp ((contDiff_fst.mul (Real.contDiff_sin.comp hy)).prodMk
    ((longitudinal 2).contDiff.comp contDiff_snd))

theorem datum_smooth (hF : ContDiff ℝ ∞ F) (δ : ℝ) :
    ContDiff ℝ ∞ (datum F δ) :=
  (datum_joint hF).comp (contDiff_const.prodMk contDiff_id)

theorem datum_periodic (F : ℝ × ℝ → MHD.State) (δ : ℝ) (i : Fin 2) :
    Function.Periodic (datum F δ) (ax.period i) := by
  intro z
  have hx : longitudinal 2 (e (some i.succ)) = 0 := by
    simp [longitudinal, e, Pi.single_apply]
  have hy : Real.sin (transverse (z + period i • e (some i.succ)) 0) =
      Real.sin (transverse z 0) := by
    have hne : (1 : Fin 3) ≠ 2 := by decide
    fin_cases i <;> norm_num [transverse, period, e, Pi.single_apply, hne]
  simp only [datum, ax, axes_period, map_add, map_smul, hx, smul_zero, add_zero, hy]

/-- Differentiating at fixed amplitude amounts to setting the amplitude
component of each direction equal to zero. -/
private theorem joint_mixed (hF : ContDiff ℝ ∞ F) (α : List (Index 2)) :
    ContDiff ℝ ∞ (fun z : ℝ × Space 2 => mixed e α (datum F z.1) z.2) := by
  induction α using List.reverseRecOn with
  | nil => exact datum_joint hF
  | append_singleton α i ih =>
    let H := fun z : ℝ × Space 2 => mixed e α (datum F z.1) z.2
    have h : ContDiff ℝ ∞ (fun z => fderiv ℝ H z (0,e i)) :=
      (ih.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
    have eq : (fun z : ℝ × Space 2 => mixed e (α ++ [i]) (datum F z.1) z.2) =
        (fun z => fderiv ℝ H z (0,e i)) := by
      funext z
      rw [Cusp.Embedding.mixed_append]
      have fixed := (hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have deriv := ((ih.differentiable (by simp)) z).hasFDerivAt.comp z.2 fixed
      exact DFunLike.congr_fun deriv.fderiv (e i)
    rw [eq]
    exact h

private abbrev Cylinder := ℝ × Icc (lower 1) (upper 1 period)

private def slab (D : ℝ) : Set Cylinder := Icc (-D) D ×ˢ univ

private theorem compact_slab (D : ℝ) : IsCompact (slab D) :=
  isCompact_Icc.prod isCompact_univ

private theorem outside {z : Cylinder} (hz : z ∉ slab D) :
    D < |longitudinal 2 (ax.cylinder 0 z)| := by
  rw [(ax.cylinder_coord 0 z).2]
  exact lt_of_not_ge fun h => hz ⟨abs_le.mp h, mem_univ _⟩

private theorem lift_continuous : Continuous (fun z : ℝ × Cylinder => (z.1,ax.cylinder 0 z.2)) :=
  continuous_fst.prodMk (ax.cylinder_continuous.comp (continuous_const.prodMk continuous_snd))

private def density (F : ℝ × ℝ → MHD.State) (N : ℕ) (δ : ℝ) (z : Cylinder) : ℝ :=
  spatialDensity e none N (datum F δ) (fun _ => MHD.rest) (ax.cylinder 0 z)

private theorem density_continuous (hF : ContDiff ℝ ∞ F) (N : ℕ) :
    Continuous (Function.uncurry (density F N)) := by
  unfold Function.uncurry density spatialDensity
  apply continuous_finset_sum
  intro α _
  have hbase : ContDiff ℝ ∞ (mixed e α (fun _ : Space 2 => MHD.rest)) :=
    Cusp.Embedding.mixed_smooth e α contDiff_const
  exact (((joint_mixed hF α).continuous.comp lift_continuous).sub
    (hbase.continuous.comp lift_continuous.snd)).norm.pow 2

private theorem density_outside (htail : ∀ e x, D ≤ |x| → F (e,x) = MHD.rest)
    (N : ℕ) (δ : ℝ) (z : Cylinder) (hz : z ∉ slab D) : density F N δ z = 0 := by
  have h : datum F δ =ᶠ[𝓝 (ax.cylinder 0 z)] fun _ => MHD.rest := by
    filter_upwards [(isOpen_lt continuous_const (longitudinal 2).continuous.abs).eventually_mem
      (outside hz)] with w hw
    exact htail _ _ (le_of_lt hw)
  apply Finset.sum_eq_zero
  intro α _
  rw [(Cusp.Germ.mixed_eventuallyEq e α h).eq_of_nhds, sub_self, norm_zero]
  norm_num

/-- Uniform containment only has to be checked on the compact slab. -/
private theorem eventually_safe (hF : ContDiff ℝ ∞ F)
    (hzero : ∀ x, F (0,x) = MHD.rest) (htail : ∀ e x, D ≤ |x| → F (e,x) = MHD.rest)
    (hρ : 0 < ρ) :
    ∀ᶠ δ : ℝ in 𝓝 0, ∀ z, datum F δ (ax.cylinder 0 z) ∈ Metric.closedBall MHD.rest ρ := by
  have small : ∀ᶠ δ : ℝ in 𝓝 0, ∀ z ∈ slab D,
      datum F δ (ax.cylinder 0 z) ∈ Metric.ball MHD.rest ρ := by
    apply (compact_slab D).eventually_forall_of_forall_eventually
    intro z _
    have h := (datum_joint hF).continuous.comp lift_continuous
    apply (Metric.isOpen_ball.preimage h).eventually_mem
    change datum F 0 (ax.cylinder 0 z) ∈ Metric.ball MHD.rest ρ
    rw [datum_zero hzero]
    exact Metric.mem_ball_self hρ
  filter_upwards [small] with δ hδ
  intro z
  by_cases hz : z ∈ slab D
  · exact Metric.ball_subset_closedBall (hδ z hz)
  · unfold datum
    rw [htail _ _ (outside hz).le]
    exact Metric.mem_closedBall_self hρ.le

/-- The integral is continuous for every finite cut-off on the word length. -/
private theorem density_integral_continuous (hF : ContDiff ℝ ∞ F)
    (htail : ∀ e x, D ≤ |x| → F (e,x) = MHD.rest) (N : ℕ) :
    Continuous (fun δ => ∫ z, density F N δ z ∂vol) := by
  have h := continuous_parametric_integral_of_continuous (μ := vol)
    (density_continuous hF N) (compact_slab D)
  have eq (δ : ℝ) : (∫ z in slab D, density F N δ z ∂vol) = ∫ z, density F N δ z ∂vol :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (density_outside htail N δ)
  simp_rw [eq] at h
  exact h

private theorem fixed_parameter {G : ℝ → Cylinder → ℝ}
    (h : Continuous (Function.uncurry G)) (δ : ℝ) : Continuous (G δ) :=
  h.comp (show Continuous (fun z : Cylinder => (δ,z)) from continuous_const.prodMk continuous_id)

private theorem density_integrable (hF : ContDiff ℝ ∞ F)
    (htail : ∀ e x, D ≤ |x| → F (e,x) = MHD.rest) (N : ℕ) (δ : ℝ) :
    Integrable (density F N δ) vol := by
  have h := fixed_parameter (density_continuous hF N) δ
  exact h.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (compact_slab D) (density_outside htail N δ))

private theorem density_integral_zero (hzero : ∀ x, F (0,x) = MHD.rest) (N : ℕ) :
    (∫ z, density F N 0 z ∂vol) = 0 := by
  have eq : density F N 0 = 0 := by
    funext z
    simp [density, spatialDensity, datum_zero hzero]
  rw [eq]
  exact integral_zero _ _

/-- Initial data for the native regular step, with a constant reference field,
radius one in the longitudinal label and energy budget one. -/
theorem eventually_sliceBound (hF : ContDiff ℝ ∞ F) (hzero : ∀ x, F (0,x) = MHD.rest)
    (htail : ∀ e x, D ≤ |x| → F (e,x) = MHD.rest) (hρ : 0 < ρ) :
    ∀ᶠ δ : ℝ in 𝓝 0, ContDiff ℝ ∞ (datum F δ) ∧
      (∀ i, Function.Periodic (datum F δ) (ax.period i)) ∧
      SliceBound ax vol (fun _ => MHD.rest) (Metric.closedBall MHD.rest ρ) (datum F δ) 0 1 := by
  let N := 2 * Weights.sob (2 + 1) + 1
  have small : ∀ᶠ δ : ℝ in 𝓝 0, (∫ z, density F N δ z ∂vol) < 1 := by
    apply (isOpen_lt (density_integral_continuous hF htail N) continuous_const).eventually_mem
    change (∫ z, density F N 0 z ∂vol) < 1
    rw [density_integral_zero hzero]
    exact zero_lt_one
  filter_upwards [eventually_safe hF hzero htail hρ, small] with δ hδ hbound
  exact ⟨datum_smooth hF δ, datum_periodic F δ, hδ, density_integrable hF htail N δ, hbound.le⟩

end
end MHDFourCusp.AmplitudeSlice
