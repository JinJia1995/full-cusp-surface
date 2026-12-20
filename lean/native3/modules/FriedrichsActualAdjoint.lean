import FriedrichsScaledOperator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped InnerProductSpace
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem kernel_weighted_pair_integrable (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (u v : L2Cylinder p q E) :
    Integrable (fun a : Cylinder3 p q × Point 2 =>
      k a.2 * ⟪u a.1, v (a.1-cover3 a.2)⟫_ℝ)
      ((volume : Measure (Cylinder3 p q)).prod volume) := by
  let F := fun a : Cylinder3 p q × Point 2 => k a.2 * ⟪u a.1, v (a.1-cover3 a.2)⟫_ℝ
  have hshift : Measurable (fun a : Cylinder3 p q × Point 2 => a.1-cover3 a.2) :=
    measurable_fst.sub (measurable_cover3.comp measurable_snd)
  have hu : StronglyMeasurable (fun a : Cylinder3 p q × Point 2 => u a.1) :=
    (Lp.stronglyMeasurable u).comp_measurable measurable_fst
  have hv := (Lp.stronglyMeasurable v).comp_measurable hshift
  have hF : StronglyMeasurable F :=
    ((hk.measurable.comp measurable_snd).stronglyMeasurable).mul (hu.inner hv)
  change Integrable F _
  apply (integrable_prod_iff' hF.aestronglyMeasurable).mpr
  have hs (z : Point 2) : MeasurePreserving (fun x : Cylinder3 p q => x-cover3 z) volume volume := by
    simpa [sub_eq_add_neg] using cylinder3_translation (-(cover3 z))
  let g := fun z (x : Cylinder3 p q) =>
    ‖k z‖ * (‖u x‖ ^ 2 + ‖v (x-cover3 z)‖ ^ 2)
  have sqU : Integrable (fun x : Cylinder3 p q => ‖u x‖ ^ 2) :=
    (Lp.memLp u).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have sqV (z : Point 2) : Integrable (fun x : Cylinder3 p q => ‖v (x-cover3 z)‖ ^ 2) :=
    ((Lp.memLp v).comp_measurePreserving (hs z)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hg (z : Point 2) : Integrable (g z) := (sqU.add (sqV z)).const_mul _
  have hb (x : Cylinder3 p q) (z : Point 2) : ‖F (x,z)‖ ≤ g z x := by
    simp only [F,g,norm_mul]
    apply mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    nlinarith [sq_nonneg (‖u x‖ - ‖v (x-cover3 z)‖), sq_nonneg ‖u x‖, sq_nonneg ‖v (x-cover3 z)‖]
  have hsec (z : Point 2) : Integrable (fun x : Cylinder3 p q => F (x,z)) :=
    (hg z).mono' (hF.comp_measurable (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hb x z)
  refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
  let C := (∫ x : Cylinder3 p q, ‖u x‖ ^ 2) + ∫ x : Cylinder3 p q, ‖v x‖ ^ 2
  have hdom : Integrable (fun z => ‖k z‖ * C) :=
    (hk.integrable_of_hasCompactSupport hc).norm.mul_const _
  apply hdom.mono'
    hF.norm.integral_prod_left'.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro z
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  apply (integral_mono (hsec z).norm (hg z) (fun x => hb x z)).trans_eq
  simp only [g, integral_const_mul, integral_add sqU (sqV z)]
  congr 2
  have hm : MeasurePreserving (MeasurableEquiv.addRight (-(cover3 (p := p) (q := q) z)))
      volume volume := by simpa [sub_eq_add_neg] using hs z
  exact hm.integral_comp' (fun x : Cylinder3 p q => ‖v x‖ ^ 2)

theorem compactKernelCLM_adjoint (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (he : ∀ z, k (-z) = k z) (u v : L2Cylinder p q E) :
    ⟪u, compactKernelCLM k hk hc hs v⟫_ℝ =
      ⟪compactKernelCLM k hk hc hs u, v⟫_ℝ := by
  have ha := kernel_weighted_pair_integrable k hk hc u v
  have hb₀ := kernel_weighted_pair_integrable k hk hc v u
  have hb : Integrable (fun a : Cylinder3 p q × Point 2 =>
        k a.2 * ⟪u (a.1-cover3 a.2), v a.1⟫_ℝ)
      ((volume : Measure (Cylinder3 p q)).prod volume) := by
    simpa only [real_inner_comm (u _) (v _)] using hb₀
  have hz0 : ∀ z ∉ kernelCell p q, k z = 0 := fun _ hz =>
    image_eq_zero_of_nmem_tsupport (fun hz' => hz (hs hz'))
  have hk2 : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    hk.memLp_of_hasCompactSupport hc
  have hsec (w : L2Cylinder p q E) (x : Cylinder3 p q) :
      Integrable (fun z => k z • w (x-cover3 z)) := by
    apply (integrableOn_iff_integrable_of_support_subset
      (fun z hz => by_contra fun hn => hz (by rw [hz0 z hn, zero_smul]))).mp
    exact kernel_cell_integrable k hk2 w x
  have htrans (z : Point 2) :
      (∫ x : Cylinder3 p q, k z * ⟪u x, v (x-cover3 z)⟫_ℝ) =
        ∫ x : Cylinder3 p q, k (-z) * ⟪u (x-cover3 (-z)), v x⟫_ℝ := by
    have hcov : cover3 (p := p) (q := q) (-z) = -cover3 z := by simp [cover3, AddCircle.coe_neg]
    have hm : MeasurePreserving
        (MeasurableEquiv.addRight (cover3 (p := p) (q := q) z)) volume volume :=
      cylinder3_translation (cover3 z)
    have heq := hm.integral_comp'
      (fun x : Cylinder3 p q => k z * ⟪u x, v (x-cover3 z)⟫_ℝ)
    change (∫ x : Cylinder3 p q, k z * ⟪u (x + cover3 z), v ((x+cover3 z)-cover3 z)⟫_ℝ) =
      ∫ x : Cylinder3 p q, k z * ⟪u x, v (x-cover3 z)⟫_ℝ at heq
    simpa only [hcov, he z, sub_neg_eq_add, add_sub_cancel_right] using heq.symm
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  calc
    _ = ∫ x : Cylinder3 p q, ⟪u x, coveredKernel k v x⟫_ℝ := by
      apply integral_congr_ae
      filter_upwards [compactKernel_ae k hk hc hs v] with x hx
      rw [hx]
    _ = ∫ x : Cylinder3 p q, ∫ z, k z * ⟪u x, v (x-cover3 z)⟫_ℝ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change ⟪u x, ∫ z, k z • v (x-cover3 z)⟫_ℝ = _
        rw [← integral_inner (𝕜 := ℝ) (hsec v x)]
        simp only [inner_smul_right]
    _ = ∫ z, ∫ x : Cylinder3 p q, k z * ⟪u x, v (x-cover3 z)⟫_ℝ :=
      integral_integral_swap ha
    _ = ∫ z, ∫ x : Cylinder3 p q, k (-z) * ⟪u (x-cover3 (-z)), v x⟫_ℝ :=
      integral_congr_ae (Filter.Eventually.of_forall htrans)
    _ = ∫ z, ∫ x : Cylinder3 p q, k z * ⟪u (x-cover3 z), v x⟫_ℝ :=
      by
        let r : Point 2 ≃ᵐ Point 2 :=
          ⟨Equiv.neg _, measurable_neg, measurable_neg⟩
        have hr : MeasurePreserving r volume volume := Measure.measurePreserving_neg _
        exact hr.integral_comp' (fun z : Point 2 =>
          ∫ x : Cylinder3 p q, k z * ⟪u (x-cover3 z), v x⟫_ℝ)
    _ = ∫ x : Cylinder3 p q, ∫ z, k z * ⟪u (x-cover3 z), v x⟫_ℝ :=
      (integral_integral_swap hb).symm
    _ = ∫ x : Cylinder3 p q, ⟪coveredKernel k u x, v x⟫_ℝ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (∫ z, k z * ⟪u (x-cover3 z), v x⟫_ℝ) = ⟪∫ z, k z • u (x-cover3 z), v x⟫_ℝ
        calc
          _ = ∫ z, ⟪v x, k z • u (x-cover3 z)⟫_ℝ := by
            apply integral_congr_ae
            exact Filter.Eventually.of_forall fun z => by
              change k z * ⟪u (x-cover3 z), v x⟫_ℝ = ⟪v x, k z • u (x-cover3 z)⟫_ℝ
              rw [inner_smul_right, real_inner_comm (v x) (u (x-cover3 z))]
          _ = ⟪v x, ∫ z, k z • u (x-cover3 z)⟫_ℝ := integral_inner (hsec u x) (v x)
          _ = _ := real_inner_comm _ _
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [compactKernel_ae k hk hc hs u] with x hx
      rw [hx]


theorem repoKernelCLM_adjoint {r : ℝ} (hr : 0 < r) (i : ℕ) (hp : r ≤ p/2) (hq : r ≤ q/2)
    (u v : L2Cylinder p q E) :
    ⟪u, repoKernelCLM hr i hp hq v⟫_ℝ = ⟪repoKernelCLM hr i hp hq u, v⟫_ℝ := by
  unfold repoKernelCLM
  exact compactKernelCLM_adjoint _ _ _ _
    (Cusp.Cartesian.smoothingBump 2 hr i).normed_neg u v

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compactKernelCLM_adjoint
#print axioms Cusp.LocalConstruction.repoKernelCLM_adjoint
