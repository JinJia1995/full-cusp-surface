import RawMeasure

/-!
# Recovering the two rough rows from the scalar estimates

Set the unused state row to zero so that both estimates use the same
output basis. The scalar bound costs μ^(-4/5). Its square thus costs
μ^(-8/5), before the spacing factor in the rough source is restored.
-/

namespace Cusp.StripNorm.Frozen
open MeasureTheory Weights
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def roughPack (j : TopTest.Jet ι E) : Output ι E := (0, j.e.w, j.e.k)

variable [FiniteDimensional ℝ E]

theorem rough_le_coordinates (j : TopTest.Jet ι E) :
    j.roughRows ≤ basisCost ι E * ∑ i, ‖coord i (roughPack j)‖ ^ 2 := by
  have hw := array_bound (roughPack j).2.1
    ((norm_fst_le (roughPack j).2).trans (norm_snd_le (roughPack j)))
  have hk := array_bound (roughPack j).2.2
    ((norm_snd_le (roughPack j).2).trans (norm_snd_le (roughPack j)))
  rw [basisCost, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (output_square (roughPack j)) (by positivity))
  refine (add_le_add hw hk).trans ?_
  linarith only [sq_nonneg ‖roughPack j‖]

variable {Ω : Type*} [TopologicalSpace Ω]

theorem roughRows_continuous (j : Ω → TopTest.Jet ι E)
    (hc : ∀ i : OutIndex ι E, Continuous (fun z => coord i (roughPack (j z)))) :
    Continuous (fun z => (j z).roughRows) := by
  have h : Continuous (fun z => roughPack (j z)) := by
    have he : (fun z => roughPack (j z)) =
        fun z => ∑ i, coord i (roughPack (j z)) • outVec ι E i :=
      funext fun z => reconstruct_output (roughPack (j z))
    rw [he]
    exact continuous_finset_sum _ fun i _ => (hc i).smul continuous_const
  exact (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp h.snd.fst).norm.pow 2).add
      (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp h.snd.snd).norm.pow 2)

variable [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

theorem measure_rough (m : Measure Ω) [IsFiniteMeasure m] (j : Ω → TopTest.Jet ι E)
    {w R : ℝ} (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hc : ∀ i : OutIndex ι E, Continuous (fun z => coord i (roughPack (j z))))
    (hb : ∀ i : OutIndex ι E,
      w * Exchange.size m 1 (fun z => coord i (roughPack (j z))) ≤ R) :
    Integrable (fun z => (j z).roughRows) m ∧
    w ^ 2 * (∫ z, (j z).roughRows ∂m) ≤ measureCost ι E * R ^ 2 := by
  let u := fun (i : OutIndex ι E) z => coord i (roughPack (j z))
  have hu (i : OutIndex ι E) : Integrable (fun z => ‖u i z‖ ^ 2) m :=
    Spatial.integrable_slice m ((hc i).norm.pow 2)
  have hs (i : OutIndex ι E) : w ^ 2 * (∫ z, ‖u i z‖ ^ 2 ∂m) ≤ R ^ 2 := by
    have he : Exchange.size m 1 (u i) ^ 2 = ∫ z, ‖u i z‖ ^ 2 ∂m := by
      simpa only [Pi.one_apply, one_mul] using Exchange.size_sq (m := m) (J := 1)
        (Filter.Eventually.of_forall fun _ => zero_le_one) (u i)
    rw [← he, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hw (Real.sqrt_nonneg _)) hR).mpr (hb i)
  have hr := Spatial.integrable_slice m (roughRows_continuous j hc)
  have hi := integral_mono hr
    ((integrable_finset_sum Finset.univ (fun i _ => hu i)).const_mul (basisCost ι E))
    (fun z => rough_le_coordinates (j z))
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hu i)] at hi
  refine ⟨hr, (mul_le_mul_of_nonneg_left hi (sq_nonneg w)).trans ?_⟩
  rw [mul_left_comm, Finset.mul_sum, measureCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (basisCost_nonneg ι E)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i)

variable {T κ : Type*} [DecidableEq κ]

theorem rough_family (m : Measure Ω) [IsFiniteMeasure m] (P : Slice.Family T Ω)
    (d N : ℕ) (t : κ) (j : T → List κ → Ω → TopTest.Jet ι E)
    (h : ∀ i : OutIndex ι E, ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length = N → ∀ s,
      Continuous (fun z => coord i (roughPack (j s α z))) ∧
      Exchange.weight (P.μ s) (s₀ d) t α *
        Exchange.size m 1 (fun z => coord i (roughPack (j s α z))) ≤
          L * (P.μ s) ^ (-(4 : ℝ)/5) * P.F s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ s,
      Integrable (fun z => (j s α z).roughRows) m ∧
      Exchange.weight (P.μ s) (s₀ d) t α ^ 2 * (∫ z, (j s α z).roughRows ∂m) ≤
        B * (P.μ s) ^ (-(8 : ℝ)/5) * (P.F s) ^ 2 := by
  choose L _hL hl using h
  let C := insert (0 : ℝ) (Finset.univ.image L)
  have hz : 0 ∈ C := Finset.mem_insert_self _ _
  let R := C.max' ⟨0,hz⟩
  have hR : 0 ≤ R := C.le_max' 0 hz
  have hmax (i : OutIndex ι E) : L i ≤ R :=
    C.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i)))
  refine ⟨measureCost ι E * R ^ 2, mul_nonneg (measureCost_nonneg ι E) (sq_nonneg _), ?_⟩
  intro α hn s
  have hp := (Real.rpow_pos_of_pos (P.pos s) (-(4 : ℝ)/5)).le
  obtain ⟨hi,hu⟩ := measure_rough m (j s α) (Exchange.weight_pos (P.pos s) (s₀ d) t α).le
    (mul_nonneg (mul_nonneg hR hp) (P.nonneg s))
    (fun i => (hl i α hn s).1)
    (fun i => (hl i α hn s).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmax i) hp) (P.nonneg s)))
  refine ⟨hi,hu.trans_eq ?_⟩
  rw [mul_pow, mul_pow, pow_two (P.μ s ^ (-(4 : ℝ)/5)), ← Real.rpow_add (P.pos s),
    show -(4 : ℝ)/5 + -4/5 = -8/5 by norm_num]
  ring

end
end Cusp.StripNorm.Frozen
