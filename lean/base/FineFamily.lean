import RawMeasure

/-!
# One bound for all the fine row squares

Each fixed coordinate has one constant for every word of length N and
every slice in the family. Take the maximum over the coordinates before
reconstructing the row. Squaring the common factor changes the exponent
of the minimum spacing from −3/10 to −3/5.
-/

namespace Cusp.StripNorm.Frozen
open MeasureTheory Weights

variable {ι E T Ω κ : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [DecidableEq κ] [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω]

theorem fine_family (m : Measure Ω) [IsFiniteMeasure m] (P : Slice.Family T Ω)
    (d N : ℕ) (t : κ) (j : T → List κ → Ω → TopTest.Jet ι E)
    (h : ∀ i : OutIndex ι E, ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length = N → ∀ s,
      Continuous (fun z => coord i (pack (j s α z))) ∧
      Exchange.weight (P.μ s) (s₀ d) t α *
        Exchange.size m 1 (fun z => coord i (pack (j s α z))) ≤
          L * (P.μ s) ^ (-(3 : ℝ)/10) * P.F s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ α : List κ, α.length = N → ∀ s,
      Integrable (fun z => (j s α z).fineRows) m ∧
      Exchange.weight (P.μ s) (s₀ d) t α ^ 2 * (∫ z, (j s α z).fineRows ∂m) ≤
        B * (P.μ s) ^ (-(3 : ℝ)/5) * (P.F s) ^ 2 := by
  choose L _hL hl using h
  let C := insert (0 : ℝ) (Finset.univ.image L)
  have hz : 0 ∈ C := Finset.mem_insert_self _ _
  let R := C.max' ⟨0,hz⟩
  have hR : 0 ≤ R := C.le_max' 0 hz
  have hmax (i : OutIndex ι E) : L i ≤ R :=
    C.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem L (Finset.mem_univ i)))
  refine ⟨measureCost ι E * R ^ 2, mul_nonneg (measureCost_nonneg ι E) (sq_nonneg _), ?_⟩
  intro α hn s
  have hp := (Real.rpow_pos_of_pos (P.pos s) (-(3 : ℝ)/10)).le
  obtain ⟨hi,hu⟩ := measure_rows m (j s α) (Exchange.weight_pos (P.pos s) (s₀ d) t α).le
    (mul_nonneg (mul_nonneg hR hp) (P.nonneg s))
    (fun i => (hl i α hn s).1)
    (fun i => (hl i α hn s).2.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hmax i) hp) (P.nonneg s)))
  refine ⟨hi,hu.trans_eq ?_⟩
  rw [mul_pow, mul_pow, pow_two (P.μ s ^ (-(3 : ℝ)/10)), ← Real.rpow_add (P.pos s),
    show -(3 : ℝ)/10 + -3/10 = -3/5 by norm_num]
  ring

end Cusp.StripNorm.Frozen
