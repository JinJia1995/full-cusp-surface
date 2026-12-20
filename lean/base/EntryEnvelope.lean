import StripStart

/-!
# The entrance maximum before controlling the spacing

At the entrance, the ordinary energy controls every mixed derivative
appearing in the spatial embedding. In particular, this argument applies
before any spacetime lower bound on the spacing has been established.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {κ D Ω : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [Nonempty Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {d N : ℕ}
  {e : κ → D} {X : ℝ → Ω → D} {u : D → Q ι E} {f : D → ℝ}
  {B : Finset (List κ)} {C a ε : ℝ}

theorem entry_envelope (hn : 8 * sob d ≤ N)
    (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hX : Continuous (Function.uncurry X))
    (hC : 0 ≤ C) (ho : ∀ β ∈ B, β.length ≤ sob d)
    (emb : ∀ γ : List κ, γ.length + sob d ≤ N → ∀ z,
      ‖mixed e γ (join u f) (X a z)‖ ≤ C *
        ∑ β ∈ B, Exchange.size m 1 (fun y => mixed e β (mixed e γ (join u f)) (X a y)))
    (he : 0 ≤ ε) (hi : ordinary m N e X u f a ≤ ε^2) :
    envelope d e (join u f) X a ≤ C * B.card * ε := by
  have hc : Continuous (X a) := hX.comp (continuous_const.prodMk continuous_id)
  have regular (α : List κ) : Continuous (ordinaryTerm e X u f a α) := by
    have h₁ := (Composition.smooth e α hu).continuous.comp hc
    have h₂ := (Composition.smooth e α hf).continuous.comp hc
    exact ((((h₁.fst.norm.pow 2).add (h₂.pow 2)).add (h₁.snd.fst.fst.pow 2)).add
      (array_cont h₁.snd.fst.snd)).add
      ((h₁.snd.snd.fst.norm.pow 2).add (array_cont h₁.snd.snd.snd))
  apply (envelope_le d e (join_smooth hu hf) hX).mpr
  intro γ hγ z
  refine (emb γ (by omega) z).trans ?_
  have hb (β : List κ) (hβ : β ∈ B) :
      Exchange.size m 1 (fun y => mixed e β (mixed e γ (join u f)) (X a y)) ≤ ε := by
    have hl : γ ++ β ∈ words κ N := by
      rw [mem_words, List.length_append]
      have := ho β hβ
      omega
    have hw : (∫ y, ordinaryTerm e X u f a (γ ++ β) y ∂m) ≤ ordinary m N e X u f a :=
      Finset.single_le_sum (f := fun α => ∫ y, ordinaryTerm e X u f a α y ∂m)
        (fun _ _ => integral_nonneg (fun _ => add_nonneg (base_nonneg _ _) (state_nonneg _))) hl
    rw [← Embedding.mixed_append]
    apply (Real.sqrt_le_iff.mpr ⟨he,?_⟩)
    have hv := (Composition.smooth e (γ ++ β) (join_smooth hu hf)).continuous.comp hc
    refine le_trans ?_ (hw.trans hi)
    simp only [Pi.one_apply, one_mul]
    refine integral_mono (Cusp.Spatial.integrable_slice m (hv.norm.pow 2))
      (Cusp.Spatial.integrable_slice m (regular _)) ?_
    intro y
    simp only [Function.comp_apply, join_mixed e _ hu hf]
    unfold ordinaryTerm
    simpa only [density, one_mul, zero_ne_one, if_false, add_zero] using
      (joint_sq (N := 1) (n := 0) (mixed e (γ ++ β) u (X a y))
        (mixed e (γ ++ β) f (X a y)) zero_le_one le_rfl)
  have hs := Finset.sum_le_sum hb
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hC

end
end Cusp.StripNorm
