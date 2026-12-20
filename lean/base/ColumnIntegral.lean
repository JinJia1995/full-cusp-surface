import ColumnCompare
import SliceData

/-!
# Integrated comparison for the corrected columns

The column energy and the original strip norm use the same finite set
of derivative words, the same weights and the same measure. The pointwise
comparison constant is therefore unchanged by integration and summation.
Continuity is needed only for the coefficient fields occurring in the
two column densities.
-/

namespace Cusp.Equivalence.Compare

open MeasureTheory

theorem integral {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} {K : ℝ}
    {f g : Ω → ℝ} (hK : 1 ≤ K) (hf : Integrable f m) (hg : Integrable g m)
    (h : ∀ z, Compare K (f z) (g z)) :
    Compare K (∫ z, f z ∂m) (∫ z, g z ∂m) := by
  refine ⟨hK, ?_, ?_⟩
  · rw [← integral_const_mul]
    exact integral_mono hf (hg.const_mul K) (fun z => (h z).forward)
  · rw [← integral_const_mul]
    exact integral_mono hg (hf.const_mul K) (fun z => (h z).reverse)

theorem finset_sum {κ : Type*} {S : Finset κ} {K : ℝ} {f g : κ → ℝ}
    (hK : 1 ≤ K) (h : ∀ α ∈ S, Compare K (f α) (g α)) :
    Compare K (∑ α ∈ S, f α) (∑ α ∈ S, g α) := by
  refine ⟨hK, ?_, ?_⟩
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α hα => (h α hα).forward
  · rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α hα => (h α hα).reverse

end Cusp.Equivalence.Compare

namespace Cusp.StripNorm

open MeasureTheory Frame Chain Slice Equivalence
noncomputable section

variable {ι E Ω : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] {a K : ℝ}

/-- Coefficients on one slice. The label constraints on the differentiated
fields are kept separate from those on the background coefficients. -/
structure ColumnSlice (J : Ω → ℝ) (c : Ω → Column.Coeff ι E) (a K : ℝ) : Prop where
  one : 1 ≤ K
  positive : 0 < a
  spacing : ∀ z, (c z).J = J z
  M : Continuous (fun z => (c z).M)
  C : ∀ i, Continuous (fun z => (c z).C i)
  R : Continuous (fun z => (c z).R)
  V : Continuous (fun z => (c z).V)
  bounds : ∀ z, Bounds (c z) a K
  lower : ∀ z, Lower (c z) a
  unit : ∀ z, (c z).ℓ (c z).R = 1
  fixed : ∀ z, (c z).ℓ (c z).V = 0

/-- The quotient only occurs in the top order transverse columns. On
each regular slice the pointwise positivity of J makes it continuous. -/
theorem ColumnSlice.density_cont {J : Ω → ℝ} {c : Ω → Column.Coeff ι E}
    (hc : ColumnSlice J c a K) (hj : Continuous J) (hne : ∀ z, J z ≠ 0)
    {w : Ω → Q ι E} {p : Ω → ℝ} (hw : Continuous w) (hp : Continuous p) (N n : ℕ) :
    Continuous (fun z => columnDensity N n (c z) (w z) (p z)) := by
  have hJ : Continuous (fun z => (c z).J) := by simpa only [hc.spacing] using hj
  have hb : Continuous (fun z => base (w z) (p z)) :=
    (((hw.fst.norm.pow 2).add (hp.pow 2)).add (hw.snd.fst.fst.pow 2)).add
      (array_cont hw.snd.fst.snd)
  have hk (i : ι) : Continuous (fun z => (column (w z)).k i) :=
    (continuous_apply i).comp hw.snd.fst.snd
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (w z)) i) :=
    ((continuous_apply i).comp hw.snd.snd.snd).sub ((hk i).smul hc.V)
  have hz : Continuous (fun z => (c z).Z (column (w z))) :=
    (hc.M.clm_apply hw.snd.snd.fst).add
      (continuous_finset_sum _ fun i _ => (hc.C i).clm_apply (hy i))
  unfold columnDensity
  refine hb.add (hJ.mul ((hz.norm.pow 2).add ?_))
  by_cases he : n = N
  · simp only [if_pos he]
    apply array_cont
    apply continuous_pi
    intro i
    exact (hy i).sub (((hk i).div hJ (fun z => (hc.spacing z).trans_ne (hne z))).smul hc.R)
  · simp only [if_neg he]
    exact array_cont (continuous_pi hy)

variable {κ D T : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]

def columnTerm (N : ℕ) (e : κ → D) (X : T → Ω → D) (u : T → D → Q ι E)
    (f : T → D → ℝ) (c : T → Ω → Column.Coeff ι E) (α : List κ) (s : T) (z : Ω) : ℝ :=
  columnDensity N α.length (c s z) (mixed e α (u s) (X s z)) (mixed e α (f s) (X s z))

variable [DecidableEq κ] [Fintype κ] [MeasurableSpace Ω]

def columnTotal (m : Measure Ω) (P : Family T Ω) (d N : ℕ) (e : κ → D) (t : κ)
    (X : T → Ω → D) (u : T → D → Q ι E) (f : T → D → ℝ)
    (c : T → Ω → Column.Coeff ι E) (s : T) : ℝ :=
  ∑ α ∈ words κ N, Slice.weight P d α.length (α.count t) s ^ 2 *
    ∫ z, columnTerm N e X u f c α s z ∂m

namespace Energy

variable {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u : T → D → Q ι E} {f : T → D → ℝ}
  {c : T → Ω → Column.Coeff ι E} (h : Energy m P d N e t X u f)

include h

theorem column_term_cont (s : T) (hc : ColumnSlice (P.J s) (c s) a K) (α : List κ) :
    Continuous (columnTerm N e X u f c α s) :=
  hc.density_cont (P.cont s) (fun z => ((P.pos s).trans_le (P.lo s z)).ne')
    (h.continuous α s) ((Composition.smooth e α (h.position s)).continuous.comp (h.chart s)) _ _

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/-- The comparison for a single word before its time weight is applied. -/
theorem column_integral (s : T) (hc : ColumnSlice (P.J s) (c s) a K) (α : List κ)
    (hv : ∀ z, (c s z).ℓ (mixed e α (u s) (X s z)).2.2.1 = 0)
    (hw : ∀ z i, (c s z).ℓ ((mixed e α (u s) (X s z)).2.2.2 i) = 0) :
    Compare (columnCost K) (∫ z, columnTerm N e X u f c α s z ∂m)
      (∫ z, term P N e X u f α s z ∂m) := by
  refine Compare.integral (columnCost_one hc.one)
    (Cusp.Spatial.integrable_slice m (h.column_term_cont (c := c) s hc α))
    (Cusp.Spatial.integrable_slice m (h.term_cont α s)) ?_
  intro z
  unfold columnTerm term
  rw [← hc.spacing z]
  exact column_compare N α.length _ _ (hc.bounds z) hc.positive (hc.lower z)
    (by rw [hc.spacing]; exact (P.pos s).trans_le (P.lo s z))
    (by rw [hc.spacing]; exact P.hi s z) (hc.unit z) (hc.fixed z) (hv z) (hw z)

/-- In particular the comparison constant has no factor counting words
and no dependence on the minimum spacing. -/
theorem column_total (s : T) (hc : ColumnSlice (P.J s) (c s) a K)
    (hv : ∀ α : List κ, α.length ≤ N → ∀ z, (c s z).ℓ (mixed e α (u s) (X s z)).2.2.1 = 0)
    (hw : ∀ α : List κ, α.length ≤ N → ∀ z i, (c s z).ℓ ((mixed e α (u s) (X s z)).2.2.2 i) = 0) :
    Compare (columnCost K) (columnTotal m P d N e t X u f c s) (P.F s ^ 2) := by
  rw [← h.identity s, columnTotal, total]
  refine Compare.finset_sum (columnCost_one hc.one) ?_
  intro α hα
  have hn := mem_words.mp hα
  exact (h.column_integral (c := c) s hc α (hv α hn) (hw α hn)).scale (sq_nonneg _)

end Energy
end
end Cusp.StripNorm
