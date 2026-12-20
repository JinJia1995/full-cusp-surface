import FriedrichsScaledOperator
import FriedrichsLpCoefficient

namespace Cusp.LocalConstruction
open MeasureTheory Set Strip
open scoped ENNReal NNReal
noncomputable section

variable {p q : ℝ} [Fact (0 < p)] [Fact (0 < q)]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem compactKernelCLM_commutator (k : Point 2 → ℝ) (hk : Continuous k)
    (hc : HasCompactSupport k) (hs : tsupport k ⊆ kernelCell p q)
    (hk₀ : ∀ z, 0 ≤ k z) (hJ : ∫ z, k z = 1)
    (B : Cylinder3 p q → E →L[ℝ] E) (hB : AEStronglyMeasurable B volume)
    {K C : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K) (hC : 0 ≤ C)
    (hshift : ∀ x z, k z ≠ 0 → ‖B (x - cover3 z) - B x‖ ≤ C)
    (u : L2Cylinder p q E) :
    ‖compactKernelCLM k hk hc hs (coefficientLp B hB hK u) -
        coefficientLp B hB hK (compactKernelCLM k hk hc hs u)‖ ≤ C * ‖u‖ := by
  let J : L2Cylinder p q E →L[ℝ] L2Cylinder p q E := compactKernelCLM k hk hc hs
  let Bu := coefficientLp B hB hK u
  let BJu := coefficientLp B hB hK (J u)
  let w : L2Cylinder p q ℝ := (Lp.memLp u).norm.toLp (fun x => ‖u x‖)
  let J₀ : L2Cylinder p q ℝ →L[ℝ] L2Cylinder p q ℝ := compactKernelCLM k hk hc hs
  have hz0 : ∀ z ∉ kernelCell p q, k z = 0 :=
    fun _ hz => image_eq_zero_of_nmem_tsupport (fun hz' => hz (hs hz'))
  have hk2 : MemLp k 2 (volume.restrict (kernelCell p q)) :=
    hk.memLp_of_hasCompactSupport hc
  have hw : ⇑w =ᵐ[volume] fun x => ‖u x‖ := (Lp.memLp u).norm.coeFn_toLp
  have hBu : ⇑Bu =ᵐ[volume] fun x => B x (u x) := coefficientLp_ae B hB hK u
  have hwNorm : ‖w‖ = ‖u‖ := by
    change ‖(Lp.memLp u).norm.toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_norm]
  have hJ₀ : ‖J₀ w‖ ≤ ‖u‖ := by
    have h := compactKernelCLM_norm_bound k hk hc hs w
    simpa only [show (∫ z, ‖k z‖) = 1 by simp_rw [Real.norm_eq_abs, abs_of_nonneg (hk₀ _)]; exact hJ,
      one_mul, hwNorm] using h
  have hh : ‖J Bu - BJu‖ ≤ C * ‖J₀ w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [Lp.coeFn_sub (J Bu) BJu, compactKernel_ae k hk hc hs Bu,
      coefficientLp_ae B hB hK (J u), compactKernel_ae k hk hc hs u,
      compactKernel_ae k hk hc hs w] with x hsub hJBu hBJu hJu hJw
    change (J Bu) x = coveredKernel k Bu x at hJBu
    change (J u) x = coveredKernel k u x at hJu
    change (J₀ w) x = coveredKernel k w x at hJw
    rw [hsub, Pi.sub_apply, hJBu, show BJu x = B x (J u x) from hBJu, hJu, hJw]
    let I := kernelCell p q
    have hmul (g : Cylinder3 p q → E) : coveredKernel k g x =
        ∫ z in I, k z • g (x - cover3 z) := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by rw [hz0 z hz, zero_smul])).symm
    have uInt := kernel_cell_integrable k hk2 u x
    have bInt : IntegrableOn (fun z => k z • B (x-cover3 z) (u (x-cover3 z))) I := by
      apply (kernel_cell_integrable k hk2 Bu x).congr
      filter_upwards [(covered_shift_preserves x).quasiMeasurePreserving.ae hBu] with z hz
      exact congrArg (k z • ·) hz
    have hpair :
        coveredKernel k Bu x - B x (coveredKernel k u x) =
          ∫ z in I, k z • ((B (x-cover3 z) - B x) (u (x-cover3 z))) := by
      rw [coveredKernel_congr k hz0 _ _ hBu x, hmul, hmul,
        ← (B x).integral_comp_comm uInt,
        ← integral_sub bInt ((B x).integrable_comp uInt)]
      congr 1
      funext z
      simp only [ContinuousLinearMap.sub_apply, smul_sub, map_smul]
    rw [hpair, coveredKernel_congr k hz0 _ _ hw x]
    have wInt : IntegrableOn (fun z => k z * ‖u (x-cover3 z)‖) I := by
      apply (kernel_cell_integrable k hk2 w x).congr
      filter_upwards [(covered_shift_preserves x).quasiMeasurePreserving.ae hw] with z hz
      exact congrArg (k z * ·) hz
    have wEq : coveredKernel k (fun y => ‖u y‖) x = ∫ z in I, k z * ‖u (x-cover3 z)‖ := by
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun z hz => by change k z * _ = 0; rw [hz0 z hz, zero_mul])).symm
    rw [wEq]
    apply le_trans (norm_integral_le_of_norm_le (wInt.const_mul C) ?_)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hC
    · apply Filter.Eventually.of_forall
      intro z
      by_cases hz : k z = 0
      · simp [hz]
      have hb := ((B (x-cover3 z) - B x).le_opNorm (u (x-cover3 z))).trans
        (mul_le_mul_of_nonneg_right (hshift x z hz) (norm_nonneg _))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hk₀ z)]
      exact (mul_le_mul_of_nonneg_left hb (hk₀ z)).trans_eq (by ring)
  exact hh.trans (mul_le_mul_of_nonneg_left hJ₀ hC)


omit [Fact (0 < p)] [Fact (0 < q)] in
theorem cover3_surjective : Function.Surjective (cover3 (p := p) (q := q)) := by
  rintro ⟨x, y, z⟩
  induction y using Quotient.inductionOn with
  | _ y =>
    induction z using Quotient.inductionOn with
    | _ z =>
      refine ⟨Fin.cons x (Fin.cons y (fun _ => z)), ?_⟩
      simp [cover3]; rfl

theorem repoKernelCLM_commutator {r : ℝ} (hr : 0 < r) (i : ℕ)
    (hp : r ≤ p/2) (hq : r ≤ q/2)
    (B : Cylinder3 p q → E →L[ℝ] E) (hB : AEStronglyMeasurable B volume)
    {K : ℝ} (hK : ∀ᵐ x ∂volume, ‖B x‖ ≤ K)
    {L : ℝ≥0} (hlip : LipschitzWith L (B ∘ cover3))
    (u : L2Cylinder p q E) :
    ‖repoKernelCLM hr i hp hq (coefficientLp B hB hK u) -
        coefficientLp B hB hK (repoKernelCLM hr i hp hq u)‖ ≤
      ((L : ℝ) * (Cusp.Cartesian.smoothingBump 2 hr i).rOut) * ‖u‖ := by
  let b := Cusp.Cartesian.smoothingBump 2 hr i
  unfold repoKernelCLM
  apply compactKernelCLM_commutator _ _ _ _ b.nonneg_normed b.integral_normed B hB hK
    (mul_nonneg L.2 b.rOut_pos.le) _ u
  intro x z hz
  obtain ⟨y, rfl⟩ := cover3_surjective x
  rw [← cover3_sub]
  have h := lipschitzWith_iff_norm_sub_le.mp hlip (y-z) y
  have hz' : (y-z)-y = -z := by abel
  simp only [Function.comp_apply, hz', norm_neg] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Cusp.Cartesian.kernel_small hr i hz).le L.2)

end
end Cusp.LocalConstruction
#print axioms Cusp.LocalConstruction.compactKernelCLM_commutator
#print axioms Cusp.LocalConstruction.repoKernelCLM_commutator
