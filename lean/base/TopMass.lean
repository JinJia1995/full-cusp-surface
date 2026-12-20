import JetPair
import TopMatch
import CentralIntegrable
import JointEnergy

/-!
# A single highest order column on the full spatial strip

At the last order the tested pair is exactly the square of Z and the
corrected transverse columns. It contains no local source pieces. We
compare this square, with its spacing factor but without a cutoff, to
the corresponding summand of the original strip norm.
-/

namespace Cusp.StripNorm.Window

open MeasureTheory Weights Chain Frame Set
noncomputable section

variable {ι E κ D : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {b : Normal.Symbols ι E}
  {S : Q ι E → LocalEnergy.Form E} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {X : ℝ → Ω → D} {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {χ : Ω → ℝ}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ : ℝ} {B : Finset (List κ)} {d N : ℕ}
  (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

/-- The top test vector is Z itself. The discarded geometric and
value terms are nonnegative. -/
theorem top_square_le (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (ha : α.length = N) (L : Ω → Coupling.Pieces ι E) (z : Ω) :
    let j := (h z).jet ψ α (χ z) (L z)
    j.c.J * j.columnSquare ≤ testedCost M H * density N α.length (J τ z)
      (mixed e α (q - r) (X τ z)) (mixed e α (φ - ψ) (X τ z)) := by
  refine le_trans ?_ (w.point τ ht α z).forward
  refine (le_add_of_nonneg_left
    (baseSquare_nonneg e q r φ ψ b S α (X τ z) (h z).nonneg)).trans_eq ?_
  simp only [chartSquare, testedDensity, testVector, transverseColumns, if_pos ha]
  rfl

/-- The division in Bᵢ* uses the positive spacing on this slice. No
continuity or measurability of the local source selection L is needed. -/
theorem top_mass_continuous (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (L : Ω → Coupling.Pieces ι E) :
    let j := fun z => (h z).jet ψ α (χ z) (L z)
    Continuous (fun z => (j z).c.J * (j z).columnSquare) := by
  let c := fun z => b.coeff (q (X τ z))
  let u := fun z => mixed e α (q - r) (X τ z)
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hq := w.graph.continuous.comp hx
  have hu : Continuous u := (Composition.smooth e α w.slab.field).continuous.comp hx
  have hj : Continuous (fun z => (c z).J) := by
    rw [show (fun z => (c z).J) = J τ from funext (w.spacing τ ht)]
    exact w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hA : Continuous (fun z => S (q (X τ z))) :=
    continuous_iff_continuousAt.mpr fun z =>
      (w.metric _ (w.here τ ht z)).continuousAt.comp (x := z) hq.continuousAt
  have hR : Continuous (fun z => (c z).R) := by
    refine continuous_iff_continuousAt.mpr fun z => ?_
    have hr := (h z).regular.smooth.R.continuousAt.comp (x := z) hq.continuousAt
    exact hr
  have hk (i : ι) : Continuous (fun z => (column (u z)).k i) :=
    (continuous_apply i).comp hu.snd.fst.snd
  have hy (i : ι) : Continuous (fun z => (c z).Y (column (u z)) i) :=
    ((continuous_apply i).comp hu.snd.snd.snd).sub ((hk i).smul hq.snd.snd.fst)
  have hb (i : ι) : Continuous (fun z => Corrected.B (c z) (column (u z)) i) :=
    (hy i).sub (((hk i).div hj (fun z => (h z).positive.ne')).smul hR)
  have hz := graph_column_continuous e α hx w.graph w.ref (fun z => (h z).regular)
  exact hj.mul (testedPair_cont (y := fun z => Corrected.B (c z) (column (u z))) hA hz hz hb)

/-- The integral with the weight of a single word is bounded by the
full strip norm squared. The comparison constant is independent of α. -/
theorem top_mass [Fintype κ] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (α : List κ) (ha : α.length = N) (L : Ω → Coupling.Pieces ι E) :
    let j := fun z => (h z).jet ψ α (χ z) (L z)
    Integrable (fun z => (j z).c.J * (j z).columnSquare) m ∧
      Exchange.weight (μ τ) (s₀ d) t α ^ 2 *
        (∫ z, (j z).c.J * (j z).columnSquare ∂m) ≤
        testedCost M H * stripSize m μ J d N e t X (q - r) (φ - ψ) τ ^ 2 := by
  let j := fun z => (h z).jet ψ α (χ z) (L z)
  let Dα := fun (β : List κ) z => density N β.length (J τ z)
    (mixed e β (q - r) (X τ z)) (mixed e β (φ - ψ) (X τ z))
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hp := w.slab.jpos τ ht
  have iv : Integrable (Dα α) m := Spatial.integrable_slice m (density_cont
    ((Composition.smooth e α w.slab.field).continuous.comp hx)
    ((Composition.smooth e α w.slab.position).continuous.comp hx)
    hj (fun z => (hp z).ne') α.length N)
  have iu := Spatial.integrable_slice m (w.top_mass_continuous ht h α L)
  have hi : (∫ z, (j z).c.J * (j z).columnSquare ∂m) ≤
      testedCost M H * ∫ z, Dα α z ∂m := by
    rw [← integral_const_mul]
    exact integral_mono iu (iv.const_mul _) (w.top_square_le ht h α ha L)
  have hw : Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, Dα α z ∂m) ≤
      stripSize m μ J d N e t X (q - r) (φ - ψ) τ ^ 2 := by
    rw [stripSize_sq m μ J d N e t X _ _ τ hp]
    refine Finset.single_le_sum (f := fun β => Exchange.weight (μ τ) (s₀ d) t β ^ 2 *
      (∫ z, Dα β z ∂m)) ?_ (mem_words.mpr ha.le)
    exact fun _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun z =>
      (base_nonneg _ _).trans (base_le _ _ (hp z).le))
  refine ⟨iu, (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans ?_⟩
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hw (zero_le_one.trans w.test.one)

end
end Cusp.StripNorm.Window
