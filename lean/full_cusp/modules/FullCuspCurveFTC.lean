import FullCuspBoundary
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation

/-!
# Absolute continuity of a Lipschitz arc

Differentiate the integral of the translated curve in two ways. Motion of
the endpoints gives the displacement. Differentiation under the integral
is justified by the Lipschitz bound and almost everywhere differentiability
in one dimension. This supplies exactly the integral identity used by Arc.
-/
namespace Cusp.FullBoundary
open Set Filter MeasureTheory Cartesian
open scoped Topology NNReal

variable {n : ℕ} {γ : ℝ → Space n} {r s : ℝ} {L : ℝ≥0}

theorem lipschitz_integral (h : LipschitzWith L γ) (hrs : r ≤ s) :
    IntervalIntegrable (deriv γ) volume r s ∧ γ s-γ r = ∫ t in r..s, deriv γ t := by
  let μ := volume.restrict (Ioc r s)
  let F := fun z t : ℝ => γ (t+z)
  have cont (z) : Continuous (F z) := h.continuous.comp (continuous_id.add continuous_const)
  have integrable : Integrable (F 0) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp
      ((cont 0).intervalIntegrable _ _)
  have dom : Integrable (fun _ : ℝ => (L:ℝ)) μ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mp
      (continuous_const.intervalIntegrable _ _)
  have lip (t : ℝ) : LipschitzWith L (fun z => F z t) := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    exact (h.dist_le_mul _ _).trans (by rw [dist_add_left])
  have diff : ∀ᵐ t ∂μ, HasDerivAt (fun z => F z t) (deriv γ t) (0:ℝ) := by
    filter_upwards [ae_restrict_of_ae h.ae_differentiableAt_real] with t ht
    simpa only [Function.comp_def,one_smul,F] using
      ht.hasDerivAt.scomp_of_eq 0 ((hasDerivAt_id' (0:ℝ)).const_add t) (add_zero _).symm
  obtain ⟨intD,der⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (F := F) (x₀ := 0) (bound := fun _ => (L:ℝ)) one_pos
    (Eventually.of_forall fun z => (cont z).aestronglyMeasurable)
    integrable (aestronglyMeasurable_deriv γ μ) (Eventually.of_forall fun t => by
      rw [Real.nnabs_coe];exact (lip t).lipschitzOnWith)
    dom diff
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr intD,?_⟩
  have move : HasDerivAt (fun z : ℝ => (r+z,s+z)) (1,1) 0 :=
    ((hasDerivAt_id' _).const_add _).prodMk ((hasDerivAt_id' _).const_add _)
  have tr := intervalIntegral.integral_hasFDerivAt (h.continuous.intervalIntegrable r s)
    (h.continuous.stronglyMeasurableAtFilter _ _) (h.continuous.stronglyMeasurableAtFilter _ _)
    h.continuous.continuousAt h.continuous.continuousAt
  have key := tr.comp_hasDerivAt_of_eq 0 move (by simp)
  have eq (z : ℝ) : (∫ t, F z t ∂μ) = ∫ t in r+z..s+z, γ t := by
    rw [← intervalIntegral.integral_comp_add_right,intervalIntegral.integral_of_le hrs]
  rw [funext eq] at der
  rw [intervalIntegral.integral_of_le hrs]
  simpa using key.unique der

theorem lipschitz_integral_on (h : LipschitzOnWith L γ (Icc r s)) (hrs : r ≤ s) :
    IntervalIntegrable (deriv γ) volume r s ∧ γ s-γ r = ∫ t in r..s, deriv γ t := by
  obtain ⟨f,hf,eq⟩ := h.extend_pi
  have avoid : ∀ᵐ t : ℝ, t ≠ s := by
    rw [ae_iff]
    simpa only [not_ne_iff] using (measure_singleton (μ := volume) s)
  have he : ∀ᵐ t : ℝ, t ∈ uIoc r s → deriv γ t = deriv f t := by
    rw [uIoc_of_le hrs]
    filter_upwards [avoid] with t ht hmem
    exact (show γ =ᶠ[𝓝 t] f from eventuallyEq_of_mem (Icc_mem_nhds hmem.1
      (hmem.2.lt_of_ne ht)) eq).deriv_eq
  obtain ⟨int,ident⟩ := lipschitz_integral hf hrs
  refine ⟨int.congr (ae_restrict_iff' measurableSet_uIoc |>.mpr
    (he.mono fun _ h m => (h m).symm)),?_⟩
  rw [intervalIntegral.integral_congr_ae he,eq (right_mem_Icc.mpr hrs),
    eq (left_mem_Icc.mpr hrs),ident]

end Cusp.FullBoundary
#print axioms Cusp.FullBoundary.lipschitz_integral_on

