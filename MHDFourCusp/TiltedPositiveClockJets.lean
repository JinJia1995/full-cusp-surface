import MHDFourCusp.TiltedCollarWordComposition

/-! The position of a clock sample is not a derivative of the clock.
Only positive-order clock jets enter the ordered chain rule. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary
open Cusp Chain
open scoped ContDiff

def PositiveJetBound {S : Type} (z : S → Point) (N : ℕ) (F : S → Point → Point) :=
  (∀ p, ContDiffAt ℝ ∞ (F p) (z p)) ∧
  (∀ α : Word, 0 < α.length → α.length ≤ N → Bound (fun p => jet α (F p) (z p)))

theorem SmoothJetBound.pull_clock_positive {E S : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : S → Point} {f : S → Point → E} {F : S → Point → Point} {N : ℕ}
    (hf : SmoothJetBound (fun p => F p (z p)) N f)
    (hF : PositiveJetBound z N F) :
    SmoothJetBound z N (fun p => f p ∘ F p) := by
  refine ⟨fun p => (hf.1 p).comp _ (hF.1 p),?_⟩
  obtain ⟨A,hA,hfA⟩ := uniform_words (Q := f) (z := fun p => F p (z p))
    (N := N) (fun _ α _ hα => hf.2 α hα)
  classical
  let words := (StripNorm.words Index N).erase []
  have mem {α : Word} : α ∈ words ↔ 0 < α.length ∧ α.length ≤ N := by
    rw [Finset.mem_erase,StripNorm.mem_words,List.length_pos_iff]
  obtain ⟨B,hB,hFB⟩ := Bound.uniform_finite words (fun α p => jet α (F p) (z p))
    (fun α hα => hF.2 α (mem.mp hα).1 (mem.mp hα).2)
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
      (fun j _ => hFB (block α c j) (mem.mpr ⟨block_pos α c j, by rw [block_length]; exact (c.partSize_le j).trans hα⟩) p))
  exact mul_le_mul hD hprod (by positivity) (by positivity)


end MHDFourCusp.MHD.PressureWord.Ordinary
