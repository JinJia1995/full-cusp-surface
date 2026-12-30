import MHDFourCusp.SmallFrozenLinear
import MHDFourCusp.SmallCoefficient

/-!
# Uniform smallness of the frozen state operator

We enlarge the compact range only in the two state columns. At a fixed
point we may discard the U derivative and the normal derivative of J
when choosing a representative first jet for the frozen rows. The
upstream compact estimate then applies with the same derivative bound
D for all amplitudes and all orders, including at zero spacing.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.SmallFrozen
open Cusp Set
open PressureRows (Eigen Chart)
open SmallCoefficient (Jet Low Pieces)
open LowerMatrix (normalized)

variable {z : Q} {η : Grad Q} {e : Eigen} {K : Set Q} {ε C D : ℝ}

def envelope (K : Set Q) (D : ℝ) : Set Q :=
  (fun p : Q × H => atColumns p.1 p.2) '' (K ×ˢ Metric.closedBall 0 D)

theorem compact_envelope (hc : IsCompact K) (D : ℝ) : IsCompact (envelope K D) :=
  (hc.prod (isCompact_closedBall (0 : H) D)).image
    (continuous_fst.fst.prodMk (continuous_fst.snd.fst.prodMk continuous_snd))

theorem regular_envelope (hr : ∀ z ∈ K, (symbols e).RegularAt z)
    (hz : z ∈ envelope K D) : (symbols e).RegularAt z := by
  obtain ⟨⟨u,v⟩,⟨hu,_⟩,rfl⟩ := hz
  have h := hr u hu
  exact ⟨h.R,h.Λ,h.M,h.D⟩

theorem normalized_mem (hz : z ∈ K) (he : 0 < ε) (h₁ : ε ≤ 1)
    (h : Jet z η ε D) : normalized ε z ∈ envelope K D := by
  refine ⟨(z,ε⁻¹ • z.2.2),⟨hz,?_⟩,rfl⟩
  have hD : 0 ≤ D := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans h.residual) (pow_pos he _)
  change ε⁻¹ • z.2.2 ∈ Metric.closedBall (0 : H) D
  rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε D]
  exact h.residual.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one he.le h₁ (by decide)) hD)

/-- The first derivatives in the unscaled principal rows are chosen
independently of the value of the graph. -/
def normalizedGrad (ε : ℝ) (η : Grad Q) : Grad Q := fun j =>
  (0,(if j = normalIndex then 0 else ε⁻¹ * (η j).2.1.1, ε⁻¹ • (η j).2.1.2),
    (ε*ε)⁻¹ • (η j).2.2)

theorem normalized_match (he : ε ≠ 0) (η : Grad Q) :
    Match ε (lines η) (lines (normalizedGrad ε η)) := by
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun i => ?_⟩
  · exact (smul_inv_smul₀ he (η (index n)).2.1.2).symm
  · exact (smul_inv_smul₀ (mul_ne_zero he he) (η (index n)).2.2.1).symm
  · exact (smul_inv_smul₀ (mul_ne_zero he he) (η (index n)).2.2.2).symm
  · have hne : sideIndex i ≠ normalIndex := by simp [sideIndex,normalIndex]
    change (η (sideIndex i)).2.1.1 = ε * (if sideIndex i = normalIndex then 0
      else ε⁻¹ * (η (sideIndex i)).2.1.1)
    rw [if_neg hne,mul_inv_cancel_left₀ he]

theorem normalized_grad_bound (he : 0 < ε) (hD : 0 ≤ D)
    (h : Jet z η ε D) (j : Index) : ‖normalizedGrad ε η j‖ ≤ D := by
  unfold normalizedGrad
  rw [Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,Prod.norm_def,max_le_iff,norm_zero]
  refine ⟨hD,⟨?_,?_⟩,?_⟩
  · split
    · rwa [norm_zero]
    · rename_i hj
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,mul_comm ε D]
      exact h.other j hj
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr he),inv_mul_le_iff₀ he,
      mul_comm ε D]
    exact h.tilt j
  · have hp := mul_pos he he
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,
      mul_comm _ D,← sq]
    exact h.weak j

theorem normalized_linear (he : ε ≠ 0) (hr : (symbols e).RegularAt (normalized ε z))
    (η : Grad Q) (a : H) :
    let r := StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex
      (normalized ε z,normalizedGrad ε η) a
    StripNorm.Frozen.linear (symbols (e.scaled ε)) none normalIndex sideIndex (z,η) a =
      (ε • r.1,ε • r.2.1,r.2.2) := by
  have hf := linear_scale he hr (normalized_match he η) a
  have hu : scaleQ ε (normalized ε z) = z := by
    simp only [scaleQ,normalized,smul_inv_smul₀ he]
  rwa [hu] at hf


theorem estimate (he : 0 < ε) (hr : (symbols e).RegularAt (normalized ε z))
    (hl : ‖StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex
      (normalized ε z,normalizedGrad ε η)‖ ≤ C) (a : H) :
    let r := StripNorm.Frozen.linear (symbols (e.scaled ε)) none normalIndex sideIndex (z,η) a
    ‖r.1‖ ≤ C*ε * ‖a‖ ∧ (∀ i, ‖r.2.1 i‖ ≤ C*ε * ‖a‖) ∧ ∀ i, |r.2.2 i| ≤ C * ‖a‖ := by
  let L := StripNorm.Frozen.linear (symbols e) none normalIndex sideIndex
    (normalized ε z,normalizedGrad ε η)
  have hc : ‖L a‖ ≤ C * ‖a‖ := (L.le_opNorm a).trans
    (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have hs (b : State) (hb : ‖b‖ ≤ ‖L a‖) : ‖ε • b‖ ≤ C*ε * ‖a‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos he,mul_comm C ε,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb.trans hc) he.le
  rw [normalized_linear he.ne' hr]
  refine ⟨hs _ (norm_fst_le _),fun i => ?_,fun i => ?_⟩
  · exact hs _ ((norm_le_pi_norm (L a).2.1 i).trans
      ((norm_fst_le (L a).2).trans (norm_snd_le (L a))))
  · rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (L a).2.2 i).trans
      ((norm_snd_le (L a).2).trans ((norm_snd_le (L a)).trans hc))

/-- The constant uses only the unscaled compact range and the low
jet bound. It is fixed before the word length is chosen. -/
theorem uniform (hc : IsCompact K) (hr : ∀ z ∈ K, (symbols e).RegularAt z) (hD : 1 ≤ D) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : Chart} {x : Point} {ε : ℝ}, 0 < ε → ε ≤ 1 →
      q.e = e.scaled ε → state q x ∈ K → Low q x ε D → Pieces q x ε C := by
  have hD₀ := zero_le_one.trans hD
  have hg : ∀ z ∈ envelope K D, (symbols e).RegularAt z := fun _ => regular_envelope hr
  obtain ⟨P,hP⟩ := StripNorm.Frozen.bounded_exists (compact_envelope hc D) hg
    none normalIndex sideIndex hD₀
  refine ⟨max 1 P,le_max_left _ _,?_⟩
  intro q x ε he h₁ hq hz h
  have hk := normalized_mem hz he h₁ h
  have hp := (hP (normalized ε (state q x),normalizedGrad ε (gradient (state q) x))
    hk (normalized_grad_bound he hD₀ h)).trans (le_max_right 1 P)
  have hb (a : H) := estimate he (hg _ hk) hp a
  rw [← hq] at hb
  exact ⟨fun α => (hb ((field q α x).v,(field q α x).w)).1,
    fun α => (hb ((field q α x).v,(field q α x).w)).2.1,
    fun α => (hb ((field q α x).v,(field q α x).w)).2.2⟩

end MHDFourCusp.MHD.PressureWord.SmallFrozen
end
