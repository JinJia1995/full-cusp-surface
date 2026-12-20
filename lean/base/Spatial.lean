import Energy
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.Normed.Group.Bounded

/-!
# Differentiating the spatial integral on a regular slab

The measure may include the square of the cutoff. The dominating constant
is taken on one closed regular slab and can depend on that slab. It never
enters the energy bound. The time derivative is only needed before b.
-/
open MeasureTheory Filter Set
open scoped Topology

namespace Cusp.Spatial

variable {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] {a b t : ℝ}

/-- Continuous extensions may be chosen outside the closed slab.
The identity for the time derivative is imposed only on [a,b). -/
structure Density (Z : Type*) [TopologicalSpace Z] (a b : ℝ) where
  val : ℝ → Z → ℝ
  rate : ℝ → Z → ℝ
  joint : Continuous (fun p : ℝ × Z => val p.1 p.2)
  speed : Continuous (fun p : ℝ × Z => rate p.1 p.2)
  deriv : ∀ u ∈ Ico a b, ∀ z, HasDerivAt (fun s => val s z) (rate u z) u

variable (m : Measure Z) [IsFiniteMeasure m]

theorem integrable_slice {f : Z → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (isClosed_tsupport f).isCompact

theorem continuous_integral {f : ℝ → Z → ℝ}
    (hf : Continuous (fun p : ℝ × Z => f p.1 p.2)) :
    Continuous (fun t => ∫ z, f t z ∂m) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := t-1) (b := t+1) |>.prod
    (isCompact_univ (X := Z))).exists_bound_of_continuousOn hf.continuousOn
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · apply Eventually.of_forall
    intro u
    have hu : Continuous (f u) := hf.comp (continuous_const.prodMk continuous_id)
    exact hu.aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (sub_lt_self t zero_lt_one) (lt_add_one t)] with u hu
    exact Eventually.of_forall (fun z => hM (u,z) ⟨hu,mem_univ z⟩)
  · exact integrable_const M
  · apply Eventually.of_forall
    intro z
    have hz : Continuous (fun u => f u z) := hf.comp (continuous_id.prodMk continuous_const)
    exact hz.tendsto t

namespace Density

variable (f : Density Z a b)

noncomputable def mass (m : Measure Z) (f : Density Z a b) (t : ℝ) :=
  ∫ z, f.val t z ∂m

noncomputable def change (m : Measure Z) (f : Density Z a b) (t : ℝ) :=
  ∫ z, f.rate t z ∂m

theorem int_val (t : ℝ) : Integrable (f.val t) m :=
  integrable_slice m (f.joint.comp (continuous_const.prodMk continuous_id))

theorem int_rate (t : ℝ) : Integrable (f.rate t) m :=
  integrable_slice m (f.speed.comp (continuous_const.prodMk continuous_id))

theorem mass_cont : Continuous (mass m f) := continuous_integral m f.joint

theorem mass_right (ht : t ∈ Ico a b) :
    HasDerivWithinAt (mass m f) (change m f t) (Ici t) t := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left]
  let Q (s : ℝ) (z : Z) := (f.val s z - f.val t z) / (s-t)
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := a) (b := b) |>.prod
    (isCompact_univ (X := Z))).exists_bound_of_continuousOn f.speed.continuousOn
  have hlim : Tendsto (fun s => ∫ z, Q s z ∂m) (𝓝[>] t) (𝓝 (change m f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    · apply Eventually.of_forall
      intro s
      exact (((int_val m f s).sub (int_val m f t)).div_const (s-t)).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT ht.2] with s hs
      apply Eventually.of_forall
      intro z
      have hz : Continuous (fun u => f.val u z) :=
        f.joint.comp (continuous_id.prodMk continuous_const)
      obtain ⟨v,hv,eq⟩ := exists_hasDerivAt_eq_slope (fun u => f.val u z)
        (fun u => f.rate u z) hs.1 hz.continuousOn
        (fun u hu => f.deriv u ⟨ht.1.trans hu.1.le,hu.2.trans hs.2⟩ z)
      change f.rate v z = Q s z at eq
      rw [← eq]
      exact hM (v,z) ⟨⟨ht.1.trans hv.1.le,(hv.2.trans hs.2).le⟩,mem_univ z⟩
    · exact integrable_const M
    · apply Eventually.of_forall
      intro z
      have h := (f.deriv t ht z).hasDerivWithinAt (s := Ici t)
      rw [hasDerivWithinAt_iff_tendsto_slope, Ici_diff_left] at h
      exact h.congr' (Eventually.of_forall (fun s => by simp only [slope_def_field, Q]))
  apply hlim.congr'
  apply Eventually.of_forall
  intro s
  rw [slope_def_field]
  simp only [Q, mass]
  rw [integral_div, integral_sub (int_val m f s) (int_val m f t)]

end Density
end Cusp.Spatial
