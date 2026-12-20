import FriedrichsKernelConsistency
import FriedrichsTranslationFTC
import FriedrichsActualCommutator
import FriedrichsCylinderInterpolation

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal ContDiff
noncomputable section

variable {p q r : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem cylinder_translation_defect (u : Cylinder3 p q → E)
    (D : Cylinder3 p q → Point 2 →L[ℝ] E)
    (hD : ∀ z, HasFDerivAt (u ∘ cover3) (D (cover3 z)) z)
    (hDm : ∀ z, Measurable (fun x => ‖D x z‖ₑ))
    (hDc : ∀ z d : Point 2, Continuous (fun t : ℝ => D (cover3 (z+t • d)) d))
    (d : Point 2) :
    eLpNorm (fun x => u (x - cover3 d) - u x) 2 volume ≤
      eLpNorm (fun x => D x (-d)) 2 volume := by
  let T := fun (t : ℝ) (x : Cylinder3 p q) => x + cover3 (t • (-d))
  have ht (z : Point 2) (t : ℝ) : T t (cover3 z) = cover3 (z+t • (-d)) := by
    simp [T, cover3, AddCircle.coe_add]
  have hs (t : ℝ) : MeasurePreserving (T t) volume volume := cylinder3_translation _
  have hTm : Measurable (fun p : Cylinder3 p q × ℝ => T p.2 p.1) :=
    measurable_fst.add (measurable_cover3.comp (measurable_snd.smul_const (-d)))
  have hc (x : Cylinder3 p q) : Continuous (fun t => D (T t x) (-d)) := by
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simpa only [ht] using hDc z (-d)
  have hder (x : Cylinder3 p q) (t : ℝ) :
      HasDerivAt (fun s => u (T s x)) ((1 : ℝ) • D (T t x) (-d)) t := by
    obtain ⟨z,rfl⟩ := cover3_surjective x
    simp only [ht, one_smul]
    have hl : HasDerivAt (fun s : ℝ => z+s • (-d)) (-d) t := by
      simpa using (((hasDerivAt_id' t).smul_const (-d)).const_add z)
    exact (hD (z+t • (-d))).comp_hasDerivAt t hl
  have hh := directional_translation_eLpNorm T hs hTm u (fun x => D x (-d))
    (hDm (-d)) hc 1 hder
  have hz : cover3 (p := p) (q := q) 0 = 0 := by simp [cover3]
  have hn : cover3 (p := p) (q := q) (-d) = -cover3 d := by
    rw [← zero_sub d, cover3_sub, hz, zero_sub]
  simpa only [T, one_smul, zero_smul, hz, hn, add_zero, ← sub_eq_add_neg,
    enorm_one, one_mul] using hh

theorem repoKernelCLM_consistency (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u : Cylinder3 p q → E) (hum : Measurable u) (hu : MemLp u 2 volume)
    (D : Cylinder3 p q → Point 2 →L[ℝ] E)
    (hD : ∀ z, HasFDerivAt (u ∘ cover3) (D (cover3 z)) z)
    (hDm : ∀ z, Measurable (fun x => ‖D x z‖ₑ))
    (hDc : ∀ z d : Point 2, Continuous (fun t : ℝ => D (cover3 (z+t • d)) d))
    (M : ℝ≥0∞) (hM : ∀ d, eLpNorm (fun x => D x d) 2 volume ≤ ‖d‖ₑ * M) :
    eLpNorm (⇑(repoKernelCLM hr i hp hq (hu.toLp u) - hu.toLp u)) 2 volume ≤
      ENNReal.ofReal ((Cusp.Cartesian.smoothingBump 2 hr i).rOut) * M := by
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  let k := b.normed volume
  let U := hu.toLp u
  have hs := repoKernel_tsupport_cell hr i hp hq
  have hzero : ∀ z ∉ kernelCell p q, k z = 0 := fun z hz =>
    image_eq_zero_of_nmem_tsupport (fun hz' => hz (hs hz'))
  have hk2 : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    b.continuous_normed.memLp_of_hasCompactSupport b.hasCompactSupport_normed
  have hInt (x : Cylinder3 p q) : Integrable (fun z => k z • u (x - cover3 z)) := by
    have hU := kernel_cell_integrable k hk2 U x
    have hcell : MeasurableSet (kernelCell p q) :=
      coordinates3.measurable (MeasurableSet.univ.prod (measurableSet_Icc.prod measurableSet_Icc))
    have huI : IntegrableOn (fun z => k z • u (x - cover3 z)) (kernelCell p q) := by
      apply hU.congr
      filter_upwards [(covered_shift_preserves x).quasiMeasurePreserving.ae hu.coeFn_toLp] with z hz
      exact congrArg (k z • ·) hz
    rw [← integrable_indicator_iff hcell] at huI
    have he (z : Point 2) : (kernelCell p q).indicator (fun z => k z • u (x - cover3 z)) z =
        k z • u (x - cover3 z) := by
      by_cases hz : z ∈ kernelCell p q
      · exact indicator_of_mem hz _
      · rw [indicator_of_not_mem hz, hzero z hz, zero_smul]
    have hfun := funext he
    rwa [hfun] at huI
  have hmeas : Measurable (fun p : Cylinder3 p q × Point 2 =>
      ‖u (p.1 - cover3 p.2) - u p.1‖ₑ) :=
    ((hum.comp (measurable_fst.sub (measurable_cover3.comp measurable_snd))).sub
      (hum.comp measurable_fst)).enorm
  have hh := kernel_difference_eLpNorm (fun z x => x - cover3 z) u k b.nonneg_normed
    b.continuous_normed.measurable b.integrable_normed b.integral_normed
    (ENNReal.ofReal b.rOut * M) hmeas hInt (fun z hz =>
      (cylinder_translation_defect u D hD hDm hDc z).trans ((hM (-z)).trans (by
        rw [enorm_neg, ← ofReal_norm]
        exact mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Cusp.Cartesian.kernel_small hr i hz).le) _)))
  have ha : (⇑(repoKernelCLM hr i hp hq U - U) : Cylinder3 p q → E) =ᵐ[volume]
      (fun x => (∫ z, k z • u (x - cover3 z)) - u x) := by
    filter_upwards [Lp.coeFn_sub (repoKernelCLM hr i hp hq U) U,
      compactKernel_ae k b.continuous_normed b.hasCompactSupport_normed hs U,
      hu.coeFn_toLp] with x hsub hj hux
    exact hsub.trans (by
      change repoKernelCLM hr i hp hq U x - U x = _
      rw [show repoKernelCLM hr i hp hq U x = coveredKernel k U x from hj, hux,
        coveredKernel_congr k hzero U u hu.coeFn_toLp x]
      rfl)
  rwa [eLpNorm_congr_ae ha]

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.cylinder_translation_defect
#print axioms Cusp.LocalConstruction.repoKernelCLM_consistency
