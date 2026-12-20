import LowBalance
import UniformTest
import JointEnergy

/-!
# Lower order columns on the full strip

The coefficient terms with a factor J are summed before integration.
At each lower order the multiplier with parameter zero contains the
whole column square. The extra geometric and value squares are nonnegative.
-/

namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence Set
open scoped ContDiff Topology
noncomputable section

variable {E T κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace T] {f : Coercive.Family T E} [Fintype κ] [DecidableEq κ]

def lowMass (d N : ℕ) (t : κ) (ρ : ℝ) (v : LowTest.Columns f (List κ)) :=
  Orders.weighted (lowWords κ N) (lowPower d t) ρ (fun i =>
    v.p.j.J v.p.j.t v.p.j.a * (f.sq v.p.j.k (v.Z i) + (v.Y i)^2))

variable {d N : ℕ} {t : κ}

/-- A common comparison constant can be taken outside the finite sum.
The missing top order contributes a nonnegative term. -/
theorem low_sum_le {ρ₀ L : ℝ} (hr : 0 < ρ₀) (hl : 0 ≤ L)
    {u v : List κ → ℝ} (hv : ∀ α, 0 ≤ v α)
    (h : ∀ α : List κ, α.length < N → u α ≤ L * v α) :
    Orders.weighted (lowWords κ N) (lowPower d t) ρ₀ u ≤
      L * ∑ α ∈ words κ N, ρ ρ₀ (s₀ d) α.length (α.count t) ^ 2 * v α := by
  refine le_trans (b := L * ∑ α ∈ lowWords κ N,
    ρ ρ₀ (s₀ d) α.length (α.count t) ^ 2 * v α) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α ha => ?_
    have hw : ρ₀ ^ (2 * lowPower d t α) = ρ ρ₀ (s₀ d) α.length (α.count t) ^ 2 := by
      unfold lowPower timeCount Bootstrap.exponent ρ
      rw [two_mul, Real.rpow_add hr, pow_two]
    rw [hw, mul_left_comm L]
    exact mul_le_mul_of_nonneg_left (h α (mem_lowWords.mp ha)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun α _ _ => mul_nonneg (sq_nonneg _) (hv α))) hl

variable {ι D : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] {e : κ → D} {a : κ} {y : ι → κ}
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E}
  {q r : D → Q ι E} {φ ψ η : D → ℝ} {l : D →L[ℝ] ℝ}
  {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E}
  {K : Set (Q ι E)} {M H C t₀ t₁ τ ν : ℝ} {B : Finset (List κ)}
  {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] {m : Measure Ω}
  {μ : ℝ → ℝ} {J : ℝ → Ω → ℝ} {X : ℝ → Ω → D} {χ : Ω → ℝ}

namespace Window
variable (w : Window m μ J d N e t a y X q r φ ψ b S η χ l U A U₀ B C t₀ t₁ K M H)
include w

omit [Fintype κ] [DecidableEq κ] in
/-- At multiplier zero the two test vectors in the Z pairing agree. -/
theorem low_square_le (ht : τ ∈ Icc t₀ t₁) (α : List κ) (ha : α.length < N) (z : Ω) :
    J τ z * centralSquare e q r b S α (X τ z) ≤
      testedCost M H * density N α.length (J τ z)
        (mixed e α (q - r) (X τ z)) (mixed e α (φ - ψ) (X τ z)) := by
  have hJ := w.spacing τ ht z
  have hp := w.slab.jpos τ ht z
  have hu := w.slab.upper τ ht z
  rw [← hJ] at hp hu ⊢
  have he := (w.test.compare N α (mixed e α (φ - ψ) (X τ z)) 0
    (w.physical τ ht z) w.graph w.ref (w.here τ ht z) hp hu (by norm_num)).forward
  have hs := form_nonneg (w.test.form _ (w.here τ ht z))
  refine (le_add_of_nonneg_left (baseSquare_nonneg e q r φ ψ b S α (X τ z) hs)).trans ?_
  simpa only [baseSquare, centralSquare, testedDensity, testVector, transverseColumns,
    if_neg ha.ne, zero_smul, sub_zero] using he

/-- Identifying the form and spacing removes the dependence on the
multiplier jets. No measurability of their selection is needed. -/
theorem low_mass_eq (ht : τ ∈ Icc t₀ t₁)
    (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z)) :
    (fun z => lowMass d N t (μ τ) (lowColumns e t a y b q r φ ψ S (X τ z) ν (p z))) =
      Orders.combine (lowWords κ N) (lowPower d t) (μ τ)
        (fun α z => J τ z * centralSquare e q r b S α (X τ z)) := by
  funext z
  refine Finset.sum_congr rfl fun α _ => ?_
  dsimp only
  rw [low_Y_sq e t a y b q r φ ψ S (X τ z) ν (p z) (h z).nonneg α]
  have hj : (p z).j.J (p z).j.t (p z).j.a = J τ z :=
    (g z).center.1.trans (w.spacing τ ht z)
  simp only [lowColumns, Coercive.Family.sq, hj, (g z).center.2.1,
    centralSquare, testedPair, TransportFlux.square]

theorem low_mass [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
    (ht : τ ∈ Icc t₀ t₁) (h : ∀ z, AtPoint e t a y b q r φ l U A U₀ S (X τ z))
    (p : Ω → LowTest.Point f) (g : ∀ z, LowLink e t a y b q r S η (X τ z) ν (p z)) :
    Integrable (fun z => lowMass d N t (μ τ)
      (lowColumns e t a y b q r φ ψ S (X τ z) ν (p z))) m ∧
    (∫ z, lowMass d N t (μ τ) (lowColumns e t a y b q r φ ψ S (X τ z) ν (p z)) ∂m) ≤
      testedCost M H * stripSize m μ J d N e t X (q - r) (φ - ψ) τ ^ 2 := by
  have hx : Continuous (X τ) := w.slab.chart.comp (continuous_const.prodMk continuous_id)
  have hj : Continuous (J τ) := w.slab.spacing.comp (continuous_const.prodMk continuous_id)
  have hp := w.slab.jpos τ ht
  let u := fun α z => J τ z * centralSquare e q r b S α (X τ z)
  have iu (α : List κ) : Integrable (u α) m :=
    Spatial.integrable_slice m (hj.mul (centralSquare_continuous e α hx w.graph w.ref
      (fun z => w.test.regular _ (w.here τ ht z))
      (fun z => (w.metric _ (w.here τ ht z)).continuousAt)))
  rw [w.low_mass_eq ht h p g]
  refine ⟨Orders.int_combine _ _ _ _ (fun α _ => iu α), ?_⟩
  rw [Orders.integral_combine m _ _ _ (fun α _ => iu α),
    stripSize_sq m μ J d N e t X _ _ τ hp]
  refine low_sum_le (w.slab.pos τ ht) (zero_le_one.trans w.test.one)
    (fun α => integral_nonneg fun z => (base_nonneg _ _).trans (base_le _ _ (hp z).le)) ?_
  intro α ha
  have iv := Spatial.integrable_slice m (density_cont
    ((Composition.smooth e α w.slab.field).continuous.comp hx)
    ((Composition.smooth e α w.slab.position).continuous.comp hx)
    hj (fun z => (hp z).ne') α.length N)
  rw [← integral_const_mul]
  exact integral_mono (iu α) (iv.const_mul _) (w.low_square_le ht α ha)

end Window
end
end Cusp.StripNorm
