import Probe
import PairField
import CoreVector

/-!
# One estimate for Q under each admissible test density

The same density multiplies the input and the coordinate squares.
Summing the input contribution uses its mass bound only once. The
coordinate estimates are uniform over the full family of slices and
all words below order N.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Frame Chain Frozen

variable {T Ω κ : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] [DecidableEq κ] [Fintype κ]

theorem probe_finite_sum {V : Type*} [NormedAddCommGroup V]
    (m : Measure Ω) [IsFiniteMeasure m] (P : Family T Ω) (d N : ℕ) (t : κ) (s : T)
    (v : List κ → Ω → V) (hc : ∀ α, Continuous (v α)) :
    (∫ z, P.J s z * Orders.weighted (lowWords κ N) (lowPower d t) (P.μ s)
      (fun α => ‖v α z‖ ^ 2) ∂m) =
    ∑ α ∈ lowWords κ N, Slice.weight P d α.length (α.count t) s ^ 2 *
      (∫ z, P.J s z * ‖v α z‖ ^ 2 ∂m) := by
  let w := fun α : List κ => Slice.weight P d α.length (α.count t) s
  have hw (α : List κ) : (P.μ s) ^ (2 * lowPower d t α) = w α ^ 2 :=
    squared_weight P d α.length (α.count t) s
  have he : (fun z => P.J s z * Orders.weighted (lowWords κ N) (lowPower d t) (P.μ s)
      (fun α => ‖v α z‖ ^ 2)) = fun z =>
      ∑ α ∈ lowWords κ N, w α ^ 2 * (P.J s z * ‖v α z‖ ^ 2) := by
    funext z
    rw [Orders.weighted, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by rw [hw, mul_left_comm]
  rw [he, integral_finset_sum _ (fun α _ => (Slice.int_sq m (P.cont s) (hc α)).const_mul (w α ^ 2))]
  simp only [integral_const_mul, w]

variable {ι E D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem probe_measure (m : Measure Ω) [IsFiniteMeasure m] (P : Family T Ω)
    (d N : ℕ) (e : κ → D) (t a : κ) (y : ι → κ) (b : Normal.Symbols ι E)
    (q r : T → D → Q ι E) (X : T → Ω → D) {L : ℝ} (hL : 1 ≤ L)
    (hc : ∀ s α, Continuous (fun z => qField e t a y b (q s) (r s) α (X s z)))
    (hb : ∀ s z, ∃ A B : LocalEnergy.Form E, LowerBounds (b.coeff (q s (X s z))) A B
      (lineChange e t a y b (q s) (X s z)) L)
    (hd : ∀ s, (∫ z, P.J s z * coreInput d N (P.μ s) e t (q s) (r s) (X s) z ∂m) ≤
      2 * (P.F s) ^ 2)
    (hcont : ∀ s α, Continuous (fun z => mixed e α (q s-r s) (X s z)))
    (h : ∀ i : OutIndex ι E, ∃ R : ℝ, 0 ≤ R ∧ ∀ α : List κ, α.length < N → ∀ s,
      Continuous (fun z => coord i (rawMain (rowError (b.coeff (q s (X s z)))
        (lineData e t a y (q s) (r s) α (X s z))))) ∧
      Slice.weight P d α.length (α.count t) s * Exchange.size m (P.J s)
        (fun z => coord i (rawMain (rowError (b.coeff (q s (X s z)))
          (lineData e t a y (q s) (r s) α (X s z))))) ≤ R * P.F s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s, (∫ z, P.J s z *
      coreOutput d N (P.μ s) e t a y b (q s) (r s) (X s) z ∂m) ≤ C * (P.F s) ^ 2 := by
  choose R _hR hu using h
  let M := coreRowCost ι E L * ∑ i, R i ^ 2
  let D₀ := coreChangeCost ι L
  have hM : 0 ≤ M :=
    mul_nonneg (coreRowCost_nonneg ι E L) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hD : 0 ≤ D₀ := coreChangeCost_nonneg ι L
  refine ⟨((lowWords κ N).card : ℝ) * M + D₀ * 2,
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) (mul_nonneg hD (by norm_num)), ?_⟩
  intro s
  let w := fun α : List κ => Slice.weight P d α.length (α.count t) s
  let u := fun α z => qField e t a y b (q s) (r s) α (X s z)
  let v := fun α z => mixed e α (q s-r s) (X s z)
  let g := fun α (i : OutIndex ι E) z => coord i (rawMain (rowError (b.coeff (q s (X s z)))
    (lineData e t a y (q s) (r s) α (X s z))))
  have hi := (probe_finite_sum m P d N t s v (hcont s)).symm.trans_le (hd s)
  have hα (α : List κ) (ha : α ∈ lowWords κ N) :
      w α ^ 2 * (∫ z, P.J s z * ‖u α z‖ ^ 2 ∂m) ≤
        M * P.F s ^ 2 + D₀ * (w α ^ 2 * (∫ z, P.J s z * ‖v α z‖ ^ 2 ∂m)) := by
    have hn := mem_lowWords.mp ha
    refine core_vector_integral (L := L) (ι := ι) (g := g α) m (P.cont s)
      (fun z => (P.pos s).le.trans (P.lo s z)) (hc s α) (hcont s α)
      (fun i => (hu i α hn s).1) (Slice.positive P d α.length (α.count t) s).le
      R (fun i => (hu i α hn s).2) ?_
    intro z
    obtain ⟨A,B,hz⟩ := hb s z
    exact core_vector hL hz (v α z) (rowError (b.coeff (q s (X s z)))
      (lineData e t a y (q s) (r s) α (X s z)))
  refine (probe_finite_sum m P d N t s u (hc s)).trans_le ((Finset.sum_le_sum hα).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    add_mul, mul_assoc ((lowWords κ N).card : ℝ), mul_assoc D₀]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hi hD)

end Cusp.StripNorm
