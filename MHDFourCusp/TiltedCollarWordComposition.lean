import MHDFourCusp.CollarJetAlgebra
import MHDFourCusp.PressureChain

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Chain
open scoped ContDiff

/-- A full multilinear norm bound from Cartesian words, with an
explicit constant that depends only on the order and dimension. -/
theorem iterated_norm_from_words {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point → E} {x : Point} (hf : ContDiffAt ℝ ∞ f x) (n : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ α : Word, α.length = n → ‖jet α f x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n f x‖ ≤ (Fintype.card (Fin n → Index) : ℝ) * B := by
  classical
  let A := iteratedFDeriv ℝ n f x
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro v
  have he (i : Fin n) : (∑ j : Index, v i j • Cartesian.e j) = v i := by
    ext j
    simp [Cartesian.e, Finset.sum_apply, Pi.single_apply, eq_comm]
  have hex : A v = ∑ u : Fin n → Index, (∏ i, v i (u i)) • A (Cartesian.e ∘ u) := by
    conv_lhs => rw [show v = (fun i => ∑ j : Index, v i j • Cartesian.e j) from funext (fun i => (he i).symm)]
    change A.toMultilinearMap (fun i => ∑ j : Index, v i j • Cartesian.e j) = _
    rw [A.toMultilinearMap.map_sum]
    apply Finset.sum_congr rfl
    intro u _
    exact A.toMultilinearMap.map_smul_univ (fun i => v i (u i)) (Cartesian.e ∘ u)
  rw [hex]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n → Index, (∏ i, ‖v i‖) * B := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        (fun i _ => norm_le_pi_norm (v i) (u i)))
        (by rw [← Products.unpacked u hf]; exact h (unpack u) (length_unpack u))
        (norm_nonneg _) (by positivity)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- Bounded native words and bounded clock words give bounded pulled
words. Both families are allowed to vary with the chosen cut point. -/
theorem SmoothJetBound.pull_clock {E S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : S → Point} {f : S → Point → E} {F : S → Point → Point} {N : ℕ}
    (hf : SmoothJetBound (fun p => F p (z p)) N f)
    (hF : SmoothJetBound z N F) :
    SmoothJetBound z N (fun p => f p ∘ F p) := by
  refine ⟨fun p => (hf.1 p).comp _ (hF.1 p),?_⟩
  obtain ⟨A,hA,hfA⟩ := uniform_words (Q := f) (z := fun p => F p (z p))
    (N := N) (fun _ α _ hα => hf.2 α hα)
  obtain ⟨B,hB,hFB⟩ := uniform_words (Q := F) (z := z)
    (N := N) (fun _ α _ hα => hF.2 α hα)
  intro α hα
  let C := ∑ c : OrderedFinpartition α.length,
    (Fintype.card (Fin c.length → Index) : ℝ) * A * B ^ c.length
  refine ⟨C,by dsimp [C]; positivity,fun p => ?_⟩
  change ‖jet α (f p ∘ F p) (z p)‖ ≤ C
  rw [Products.partition α (hF.1 p) (hf.1 p)]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun c _ => ?_))
  have hαc : c.length ≤ N := c.length_le.trans hα
  have hD := iterated_norm_from_words (hf.1 p) c.length hA
    (fun β e => hfA β (by rw [e]; exact hαc) p)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  have hprod : (∏ j : Fin c.length, ‖jet (block α c j) (F p) (z p)‖) ≤ B ^ c.length := by
    simpa using (Finset.prod_le_prod (fun j (_ : j ∈ Finset.univ) => norm_nonneg _)
      (fun j _ => hFB (block α c j) (by rw [block_length]; exact (c.partSize_le j).trans hα) p))
  exact mul_le_mul hD hprod (by positivity) (by positivity)

end MHDFourCusp.MHD.PressureWord.Ordinary

#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.iterated_norm_from_words
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.SmoothJetBound.pull_clock
