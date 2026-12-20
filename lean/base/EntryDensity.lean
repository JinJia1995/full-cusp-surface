import GraphInterval
import RawMeasure

/-!
# From joint derivative bounds to ordinary energies

The product norm takes a maximum over the transverse entries.
For a fixed word the ordinary density sums four scalar or state
squares and two transverse arrays of squares. Counting those terms
first gives a single constant for the entrance and both collars.
-/
namespace Cusp.StripNorm
open MeasureTheory Chain Frame
open scoped ContDiff
noncomputable section

def entryCost (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] (N : ℕ) : ℝ :=
  ((words κ N).card : ℝ) * (4 + 2 * (Fintype.card ι : ℝ))

theorem entryCost_nonneg (ι κ : Type*) [Fintype ι] [Fintype κ] [DecidableEq κ] (N : ℕ) :
    0 ≤ entryCost ι κ N := by
  unfold entryCost
  positivity

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]

theorem ordinary_pair (w : Q ι E) (p : ℝ) {r : ℝ} (h : ‖(w,p)‖ ≤ r) :
    base w p + state w ≤ (4 + 2 * (Fintype.card ι : ℝ)) * r^2 := by
  have hw : ‖w‖ ≤ r := (norm_fst_le (w,p)).trans h
  have h₂ := (norm_snd_le w).trans hw
  have hg := (norm_fst_le w.2).trans h₂
  have hs := (norm_snd_le w.2).trans h₂
  have hu := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w).trans hw) 2
  have hp := pow_le_pow_left₀ (norm_nonneg _) ((norm_snd_le (w,p)).trans h) 2
  have hj := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w.2.1).trans hg) 2
  have hk := Frozen.array_bound w.2.1.2 ((norm_snd_le w.2.1).trans hg)
  have hv := pow_le_pow_left₀ (norm_nonneg _) ((norm_fst_le w.2.2).trans hs) 2
  have hy := Frozen.array_bound w.2.2.2 ((norm_snd_le w.2.2).trans hs)
  simp only [Real.norm_eq_abs, sq_abs] at hp hj
  exact (add_le_add (add_le_add (add_le_add (add_le_add hu hp) hj) hk)
    (add_le_add hv hy)).trans_eq (by ring)

variable [NormedSpace ℝ E] {κ D Ω : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  {N : ℕ} {e : κ → D} {X : ℝ → Ω → D} {s : ℝ}
  {u : D → Q ι E} {f : D → ℝ}

theorem plain_bound (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    {z : Ω} {r : ℝ}
    (h : ∀ α : List κ, α.length ≤ N → ‖mixed e α (join u f) (X s z)‖ ≤ r) :
    plain N e X (fun _ => u) (fun _ => f) s z ≤ entryCost ι κ N * r^2 := by
  unfold plain entryCost
  have hw (α : List κ) (hα : α ∈ words κ N) := h α (mem_words.mp hα)
  have each (α : List κ) (hα : α ∈ words κ N) := ordinary_pair
    (mixed e α u (X s z)) (mixed e α f (X s z)) (r := r)
    (by rw [← join_mixed e α hu hf]; exact hw α hα)
  refine (Finset.sum_le_sum each).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]

variable [TopologicalSpace Ω]

omit [Fintype κ] [DecidableEq κ] in
theorem ordinaryTerm_cont (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hX : Continuous (X s)) (α : List κ) : Continuous (ordinaryTerm e X u f s α) := by
  have h₁ := (Composition.smooth e α hu).continuous.comp hX
  have h₂ := (Composition.smooth e α hf).continuous.comp hX
  exact ((((h₁.fst.norm.pow 2).add (h₂.pow 2)).add (h₁.snd.fst.fst.pow 2)).add
    (array_cont h₁.snd.fst.snd)).add
    ((h₁.snd.snd.fst.norm.pow 2).add (array_cont h₁.snd.snd.snd))

variable [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {B : Ω → ℝ} {S : Set Ω}

theorem entry_density (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hX : Continuous (X s)) (hS : MeasurableSet S)
    (hB : IntegrableOn (fun z => B z ^ 2) S m)
    (h : ∀ z ∈ S, ∀ α : List κ, α.length ≤ N → ‖mixed e α (join u f) (X s z)‖ ≤ B z) :
    (∫ z in S, plain N e X (fun _ => u) (fun _ => f) s z ∂m) ≤
      entryCost ι κ N * ∫ z in S, B z ^ 2 ∂m := by
  have hc : Continuous (plain N e X (fun _ => u) (fun _ => f) s) :=
    continuous_finset_sum (words κ N) (fun α _ => ordinaryTerm_cont (e := e) hu hf hX α)
  rw [← integral_const_mul]
  exact setIntegral_mono_on (Cusp.Spatial.integrable_slice m hc).integrableOn
    (hB.const_mul _) hS (fun z hz => plain_bound hu hf (h z hz))

theorem ordinary_eq_plain (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hX : Continuous (X s)) :
    ordinary m N e X u f s = ∫ z, plain N e X (fun _ => u) (fun _ => f) s z ∂m := by
  unfold ordinary plain
  exact (integral_finset_sum (words κ N) (fun α _ => Cusp.Spatial.integrable_slice m
    (ordinaryTerm_cont (e := e) hu hf hX α))).symm

theorem ordinary_bound (hu : ContDiff ℝ ∞ u) (hf : ContDiff ℝ ∞ f)
    (hX : Continuous (X s)) (hB : Integrable (fun z => B z ^ 2) m)
    (h : ∀ z, ∀ α : List κ, α.length ≤ N → ‖mixed e α (join u f) (X s z)‖ ≤ B z) :
    ordinary m N e X u f s ≤ entryCost ι κ N * ∫ z, B z ^ 2 ∂m := by
  rw [ordinary_eq_plain hu hf hX]
  simpa only [MeasureTheory.setIntegral_univ] using
    (entry_density hu hf hX MeasurableSet.univ hB.integrableOn (fun z _ => h z))

end
end Cusp.StripNorm
