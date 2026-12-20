import FrozenRows
import RowSquares

/-!
# Recovering the three fine rows from scalar estimates

Use a single basis for the whole output space of the frozen equations.
Reconstruction gives continuity and an estimate for its product norm.
The row density instead sums the transverse squares, so each of the two
transverse arrays contributes at most its cardinality times this norm
squared. The resulting constant does not depend on the derivative word.
-/

namespace Cusp.StripNorm.Frozen
open MeasureTheory
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

def pack (j : TopTest.Jet ι E) : Output ι E := (j.F.v, j.F.compat, j.F.k)

theorem array_bound {F : Type*} [NormedAddCommGroup F] (v : ι → F)
    {r : ℝ} (h : ‖v‖ ≤ r) : Equivalence.sq v ≤ (Fintype.card ι : ℝ) * r ^ 2 := by
  have ht := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((norm_le_pi_norm v i).trans h) 2)
  simpa only [Equivalence.sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using ht

theorem fine_le_pack (j : TopTest.Jet ι E) :
    j.fineRows ≤ (1 + 2 * (Fintype.card ι : ℝ)) * ‖pack j‖ ^ 2 := by
  have hv := pow_le_pow_left₀ (norm_nonneg _) (norm_fst_le (pack j)) 2
  have hc := array_bound (pack j).2.1 ((norm_fst_le (pack j).2).trans (norm_snd_le (pack j)))
  have hk := array_bound (pack j).2.2 ((norm_snd_le (pack j).2).trans (norm_snd_le (pack j)))
  exact (add_le_add (add_le_add hv hc) hk).trans_eq (by ring)

abbrev OutIndex (ι E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Fin (Module.finrank ℝ (Output ι E))

variable [FiniteDimensional ℝ E]

def coord (i : OutIndex ι E) : Output ι E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((Module.finBasis ℝ (Output ι E)).coord i)

section Constants
variable (ι E : Type*) [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

def outVec (i : OutIndex ι E) : Output ι E := Module.finBasis ℝ (Output ι E) i

def basisCost : ℝ :=
  (1 + 2 * (Fintype.card ι : ℝ)) * ∑ i, ‖outVec ι E i‖ ^ 2

def measureCost : ℝ := basisCost ι E * (Fintype.card (OutIndex ι E) : ℝ)

theorem basisCost_nonneg : 0 ≤ basisCost ι E :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem measureCost_nonneg : 0 ≤ measureCost ι E :=
  mul_nonneg (basisCost_nonneg ι E) (Nat.cast_nonneg _)

end Constants

theorem reconstruct_output (v : Output ι E) :
    v = ∑ i, coord i v • outVec ι E i :=
  ((Module.finBasis ℝ (Output ι E)).sum_repr v).symm

theorem output_square (v : Output ι E) :
    ‖v‖ ^ 2 ≤ (∑ i, ‖outVec ι E i‖ ^ 2) * ∑ i, ‖coord i v‖ ^ 2 := by
  have hb : ‖v‖ ≤ ∑ i, ‖outVec ι E i‖ * ‖coord i v‖ := calc
    _ = ‖∑ i, coord i v • outVec ι E i‖ := congrArg norm (reconstruct_output v)
    _ ≤ ∑ i, ‖coord i v • outVec ι E i‖ := norm_sum_le _ _
    _ = _ := Finset.sum_congr rfl fun _ _ => by rw [norm_smul, mul_comm]
  exact (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖outVec ι E i‖)
      (fun i => ‖coord i v‖))

theorem fine_le_coordinates (j : TopTest.Jet ι E) :
    j.fineRows ≤ basisCost ι E * ∑ i, ‖coord i (pack j)‖ ^ 2 := by
  rw [basisCost, mul_assoc]
  exact (fine_le_pack j).trans (mul_le_mul_of_nonneg_left (output_square _) (by positivity))

variable {Ω : Type*} [TopologicalSpace Ω]

theorem pack_continuous (j : Ω → TopTest.Jet ι E)
    (hc : ∀ i : OutIndex ι E, Continuous (fun z => coord i (pack (j z)))) :
    Continuous (fun z => pack (j z)) := by
  have he : (fun z => pack (j z)) = fun z => ∑ i, coord i (pack (j z)) • outVec ι E i :=
    funext fun z => reconstruct_output (pack (j z))
  rw [he]
  exact continuous_finset_sum _ fun i _ => (hc i).smul continuous_const

theorem fineRows_continuous (j : Ω → TopTest.Jet ι E)
    (hc : ∀ i : OutIndex ι E, Continuous (fun z => coord i (pack (j z)))) :
    Continuous (fun z => (j z).fineRows) := by
  have h := pack_continuous j hc
  exact ((h.fst.norm.pow 2).add (continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp h.snd.fst).norm.pow 2)).add
      (continuous_finset_sum _ fun i _ => ((continuous_apply i).comp h.snd.snd).norm.pow 2)

variable [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]

/-- No division by the common weight is necessary. The argument also
covers an empty coordinate set. -/
theorem measure_rows (m : Measure Ω) [IsFiniteMeasure m] (j : Ω → TopTest.Jet ι E)
    {w R : ℝ} (hw : 0 ≤ w) (hR : 0 ≤ R)
    (hc : ∀ i : OutIndex ι E, Continuous (fun z => coord i (pack (j z))))
    (hb : ∀ i : OutIndex ι E,
      w * Exchange.size m 1 (fun z => coord i (pack (j z))) ≤ R) :
    Integrable (fun z => (j z).fineRows) m ∧
    w ^ 2 * (∫ z, (j z).fineRows ∂m) ≤ measureCost ι E * R ^ 2 := by
  let u := fun (i : OutIndex ι E) z => coord i (pack (j z))
  have hu (i : OutIndex ι E) : Integrable (fun z => ‖u i z‖ ^ 2) m :=
    Spatial.integrable_slice m ((hc i).norm.pow 2)
  have hs (i : OutIndex ι E) : w ^ 2 * (∫ z, ‖u i z‖ ^ 2 ∂m) ≤ R ^ 2 := by
    have he : Exchange.size m 1 (u i) ^ 2 = ∫ z, ‖u i z‖ ^ 2 ∂m := by
      simpa only [Pi.one_apply, one_mul] using Exchange.size_sq (m := m) (J := 1)
        (Filter.Eventually.of_forall fun _ => zero_le_one) (u i)
    rw [← he, ← mul_pow]
    exact (sq_le_sq₀ (mul_nonneg hw (Real.sqrt_nonneg _)) hR).mpr (hb i)
  have hf := Spatial.integrable_slice m (fineRows_continuous j hc)
  have hi := integral_mono hf
    ((integrable_finset_sum Finset.univ (fun i _ => hu i)).const_mul (basisCost ι E))
    (fun z => fine_le_coordinates (j z))
  rw [integral_const_mul, integral_finset_sum _ (fun i _ => hu i)] at hi
  refine ⟨hf, (mul_le_mul_of_nonneg_left hi (sq_nonneg w)).trans ?_⟩
  rw [mul_left_comm, Finset.mul_sum, measureCost, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (basisCost_nonneg ι E)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => hs i)

end
end Cusp.StripNorm.Frozen
