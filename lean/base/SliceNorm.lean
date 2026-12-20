import CenterMass

/-!
# A uniform spatial norm from a bound on the central cylinder

Outside the central interval the physical germs agree, hence the two
spatial densities coincide. Inside we sum the squares of the derivative
bounds over the spatial words. The volume and the bounds for the fixed
profile are uniform on the whole time interval.
-/
namespace Cusp.Reg
open Set SimpleWave Strip StripNorm Entry Chain Weights MeasureTheory
open scoped ContDiff Topology

variable {D : Type*} {ι κ E : Type} [Fintype κ] [DecidableEq κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {e : κ → D} {t a : κ} {y : ι → κ}
  {θ l : D →L[ℝ] ℝ} {n : ℕ} {lo up : Point n} {R : ℝ}

theorem slice_norm (ax : Axes e t a y θ l lo up R)
    (m : Measure (ℝ × Icc lo up)) [IsLocallyFiniteMeasure m]
    (s r p d : ℝ) (base : D → E) (sb : ContDiff ℝ ∞ base) (M A : ℝ) :
    ∃ B : ℝ, ∀ q ∈ Icc s r, ∀ U V : D → E, ContDiff ℝ ∞ U → ContDiff ℝ ∞ V →
      (∀ z, z ∉ centerSet lo up p d → U =ᶠ[𝓝 (ax.cylinder q z)] V) →
      Integrable (fun z => spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z)) m →
      (∫ z, spatialDensity e t (2*sob (n+1)+1) V base (ax.cylinder q z) ∂m) ≤ A →
      (∀ z ∈ centerSet lo up p d, ∀ α ∈ Cell.spatialWords t (2*sob (n+1)+2),
        ‖mixed e α U (ax.cylinder q z)‖ ≤ M) →
      (∫ z, spatialDensity e t (2*sob (n+1)+1) U base (ax.cylinder q z) ∂m) ≤ B := by
  obtain ⟨L,_,volume,profile⟩ := center_mass ax m s r p d base sb
  let S := centerSet lo up p d
  let W := Cell.spatialWords t (2*sob (n+1)+2)
  let C := (W.card : ℝ) * (M+L)^2
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have compact : IsCompact S := center_compact lo up p d
  have meas : MeasurableSet S := compact.measurableSet
  have finite : Integrable (S.indicator (fun _ => C)) m :=
    (integrable_indicator_iff meas).mpr (integrableOn_const.mpr (Or.inr compact.measure_lt_top))
  refine ⟨L*C+A,?_⟩
  intro q hq U V su sv outside regular total inner
  let N := 2*sob (n+1)+1
  let Y := ax.cylinder q
  have cont : Continuous Y := ax.cylinder_continuous.comp (continuous_const.prodMk continuous_id)
  have integrable := integrable_of_exterior e t N m Y cont U V base su sv sb compact outside regular
  have major (z : ℝ × Icc lo up) : spatialDensity e t N U base (Y z) ≤
      S.indicator (fun _ => C) z + spatialDensity e t N V base (Y z) := by
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      refine le_trans ?_ (le_add_of_nonneg_right (spatialDensity_nonneg _ _ _ _ _ _))
      have sum : (∑ _α ∈ W, (M+L)^2) = C := by
        rw [Finset.sum_const,nsmul_eq_mul]
      rw [← sum]
      unfold spatialDensity
      refine Finset.sum_le_sum fun α hα => ?_
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add (inner z hz α hα) (profile q hq z hz α hα))) 2
    · rw [indicator_of_not_mem hz,zero_add]
      unfold spatialDensity
      refine (Finset.sum_congr rfl fun α _ => ?_).le
      rw [(Germ.mixed_eventuallyEq e α (outside z hz)).eq_of_nhds]
  have bound := integral_mono integrable (finite.add regular) major
  simp only [Pi.add_apply] at bound
  rw [integral_add finite regular,integral_indicator meas,setIntegral_const,smul_eq_mul] at bound
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_right volume hc) total)

end Cusp.Reg
