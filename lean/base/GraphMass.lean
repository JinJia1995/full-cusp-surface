import OnGraphMoment
import LowMass

/-!
# Geometry and the weighted mass of one word

Use the comparison of densities at multiplier zero. This gives one
estimate for the geometric part at all orders, including order N.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq ι] {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {K W : Set (Q ι E)} {M H : ℝ}
variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E} {φ ψ η : D → ℝ}
  {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {x : D} {d N : ℕ}
variable {Ω : Type*} [TopologicalSpace Ω] {X : ℝ → Ω → D} {χ : Ω → ℝ}
  {t₀ t₁ τ : ℝ} {J : ℝ → Ω → ℝ} {μ : ℝ → ℝ}
variable [Fintype κ] [DecidableEq κ] [MeasurableSpace Ω] [CompactSpace Ω]
  [BorelSpace Ω] [Nonempty Ω] {m : Measure Ω} [IsFiniteMeasure m]
  {B : Finset (List κ)} {C radius v ε j c R : ℝ} {left right center : Set Ω}
variable {Jt : ℝ → Ω → ℝ} {ε₀ j₀ : ℝ}
variable {T : Type*} [TopologicalSpace T] {f : Coercive.Family T E}
  {k : Costs d N c R ε (testedCost M H)} {P CD B₀ L jδ : ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w
open Geometric

omit [Fintype κ] [DecidableEq κ] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] [Nonempty Ω] in
theorem geometric_mass (ht : τ ∈ Icc t₀ t₁) (α : List κ) (z : Ω) :
    let c := b.coeff (q (X τ z))
    let u := column (mixed e α (q-r) (X τ z))
    testedPair (S (q (X τ z))) (Gₐ c u) (Gₐ c u) (Gᵢ c u) ≤
      testedCost M H * density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z)) := by
  have hp := w.slab.jpos τ ht z
  have hu := w.slab.upper τ ht z
  rw [← w.spacing τ ht z] at hp hu ⊢
  have he := (w.test.compare N α (mixed e α (φ-ψ) (X τ z)) 0
    (w.physical τ ht z) w.graph w.ref (w.here τ ht z) hp hu (by norm_num)).forward
  have hs := form_nonneg (w.test.form _ (w.here τ ht z))
  let c := b.coeff (q (X τ z))
  let u := column (mixed e α (q-r) (X τ z))
  have hz : 0 ≤ S (q (X τ z)) (c.Z u) (testVector N α.length c 0 (c.Z u)) := by
    simpa only [testVector, zero_smul, sub_zero, ite_self] using hs (c.Z u)
  refine le_trans ?_ he
  unfold testedDensity
  exact (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg hp.le (testedPair_nonneg _ hs hz)))

omit [Nonempty Ω] in
theorem word_mass (ht : τ ∈ Icc t₀ t₁) (α : List κ) (ha : α.length ≤ N) :
    let f := fun z => density N α.length (J τ z) (mixed e α (q-r) (X τ z))
        (mixed e α (φ-ψ) (X τ z))
    Integrable f m ∧ Exchange.weight (μ τ) (s₀ d) t α ^ 2 * (∫ z, f z ∂m) ≤
      (stripSize m μ J d N e t X (q - r) (φ - ψ) τ) ^ 2 := by
  let Dα := fun (β : List κ) z => density N β.length (J τ z)
    (mixed e β (q-r) (X τ z)) (mixed e β (φ-ψ) (X τ z))
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hp := w.slab.jpos τ ht
  have iv : Integrable (Dα α) m := Spatial.integrable_slice m (density_cont
    ((Composition.smooth e α w.slab.field).continuous.comp hx)
    ((Composition.smooth e α w.slab.position).continuous.comp hx)
    hj (fun z => (hp z).ne') α.length N)
  refine ⟨iv,?_⟩
  rw [stripSize_sq m μ J d N e t X _ _ τ hp]
  refine Finset.single_le_sum (f := fun β => Exchange.weight (μ τ) (s₀ d) t β ^ 2 *
    (∫ z, Dα β z ∂m)) ?_ (mem_words.mpr ha)
  exact fun _ _ => mul_nonneg (sq_nonneg _) (integral_nonneg fun z =>
    (base_nonneg _ _).trans (base_le _ _ (hp z).le))

end Window
end
end Cusp.StripNorm
