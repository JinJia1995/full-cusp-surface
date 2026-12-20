import ValueRate
import SliceData
import Pairing
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Testing the time equations for the two values

The value part of the strip density gives a bound with constant one.
Only the time derivative uses the estimate with a half power of loss.
The product norm on E × ℝ is the maximum norm, so we specify the
bilinear form for the sum of the two squares separately.
-/
namespace Cusp.ValuePair
open Frame Normal Chain MeasureTheory Slice ValueRate
open scoped ContDiff InnerProductSpace
noncomputable section

section Euclidean
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The ordinary scalar product of the state and position components. -/
def euclidean : (V × ℝ) →L[ℝ] (V × ℝ) →L[ℝ] ℝ :=
  let p := ContinuousLinearMap.fst ℝ V ℝ
  let r := ContinuousLinearMap.snd ℝ V ℝ
  let ip : V →L[ℝ] V →L[ℝ] ℝ := innerSL ℝ
  ((ContinuousLinearMap.compL ℝ (V × ℝ) V ℝ).flip p).comp (ip.comp p) +
    r.smulRight r

theorem euclidean_apply (v w : V × ℝ) :
    euclidean V v w = ⟪v.1, w.1⟫_ℝ + v.2 * w.2 := rfl

theorem euclidean_self (v : V × ℝ) : euclidean V v v = ‖v.1‖^2 + v.2^2 := by
  rw [euclidean_apply, real_inner_self_eq_norm_sq, sq v.2]

end Euclidean

variable {κ D E ι : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem project {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : κ → D) (α : List κ) {u : D → E} (hu : ContDiff ℝ ∞ u)
    (p : E →L[ℝ] V) (x : D) :
    mixed e α (p ∘ u) x = p (mixed e α u x) := by
  rw [mixed_slots e α (p.contDiff.comp hu), mixed_slots e α hu,
    p.iteratedFDeriv_comp_left (contDiff_infty.mp hu α.length).contDiffAt
      (i := α.length) le_rfl]
  rfl

variable [Fintype ι]

def column (e : κ → D) (α : List κ) (u v : D → Q ι E) (φ ψ : D → ℝ) :=
  mixed e α (values u φ - values v ψ)

theorem column_eq (e : κ → D) (α : List κ) {u v : D → Q ι E} {φ ψ : D → ℝ}
    (hu : ContDiff ℝ ∞ (u-v)) (hφ : ContDiff ℝ ∞ (φ-ψ)) (x : D) :
    column e α u v φ ψ x = ((mixed e α (u-v) x).1, mixed e α (φ-ψ) x) := by
  have hv := values_smooth hu hφ
  apply Prod.ext
  · exact (project e α hv (ContinuousLinearMap.fst ℝ E ℝ) x).symm.trans
      (project e α hu (ContinuousLinearMap.fst ℝ E (Geometry ι × State ι E)) x)
  · exact (project e α hv (ContinuousLinearMap.snd ℝ E ℝ) x).symm

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
  [CompactSpace Ω] [BorelSpace Ω] {m : Measure Ω} [IsFiniteMeasure m]

/-- Cauchy–Schwarz applied to the scalar norms controls the integral
of the absolute value of an arbitrary continuous bilinear form. -/
theorem bilinear (B : E →L[ℝ] E →L[ℝ] ℝ) {f g : Ω → E}
    (hf : Continuous f) (hg : Continuous g) :
    Integrable (fun z => B (f z) (g z)) m ∧
      (∫ z, |B (f z) (g z)| ∂m) ≤ ‖B‖ * (Exchange.size m 1 f * Exchange.size m 1 g) := by
  have hi := Spatial.integrable_slice m ((B.continuous.comp hf).clm_apply hg)
  obtain ⟨hp,he⟩ := Pairing.cauchy (m := m) (J := 1) continuous_const (fun _ => zero_le_one)
    hf.norm hg.norm
  simp only [Pi.one_apply, one_mul, abs_mul, abs_norm] at hp he
  refine ⟨hi, ?_⟩
  simp only [Exchange.size, norm_norm] at he ⊢
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (norm_nonneg B))
  rw [← integral_const_mul]
  refine integral_mono hi.abs (hp.const_mul ‖B‖) ?_
  intro z
  change |B (f z) (g z)| ≤ ‖B‖ * (‖f z‖ * ‖g z‖)
  rw [← Real.norm_eq_abs, ← mul_assoc]
  exact ((B (f z)).le_opNorm (g z)).trans
    (mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _))

variable {T : Type*} [DecidableEq κ] [Fintype κ] {P : Family T Ω} {d N : ℕ}
  {e : κ → D} {t a : κ} {y : ι → κ} {X : T → Ω → D}
  {q r : T → D → Q ι E} {φ ψ : T → D → ℝ}

theorem value_bound (h : StripNorm.Energy m P d N e t X (fun s => q s - r s)
    (fun s => φ s - ψ s)) (α : List κ) (hn : α.length ≤ N) (s : T) :
    Slice.weight P d α.length (α.count t) s *
      Exchange.size m 1 (fun z => column e α (q s) (r s) (φ s) (ψ s) (X s z)) ≤ P.F s := by
  have hc : ContDiff ℝ ∞ (column e α (q s) (r s) (φ s) (ψ s)) :=
    Composition.smooth e α (values_smooth (h.field s) (h.position s))
  refine h.dominate hn s continuous_const (fun _ => zero_le_one)
    (hc.continuous.comp (h.chart s)) ?_
  intro z
  rw [Pi.one_apply, one_mul, column_eq e α (h.field s) (h.position s), StripNorm.term]
  refine (StripNorm.pair_sq _).trans (le_trans ?_
    (StripNorm.base_le _ _ ((P.pos s).le.trans (P.lo s z))))
  simp only [StripNorm.base, Real.norm_eq_abs, sq_abs]
  exact (le_add_of_nonneg_right (sq_nonneg _)).trans
    (le_add_of_nonneg_right (Equivalence.sq_nonnegative _))

variable [DecidableEq ι] [FiniteDimensional ℝ E]
  {K U : Set (Q ι E)} {b : Symbols ι E} {C : ℝ}

/-- One constant for all derivative words, including the empty word.
Taking B to be twice the Euclidean form gives the test for the squares. -/
theorem from_evolution (h : StripNorm.Energy m P d N e t X (fun s => q s - r s)
    (fun s => φ s - ψ s)) (data : Composition.Data m P d N e t X q r K C)
    (hU : IsOpen U) (hKU : K ⊆ U) (hs : ∀ z ∈ U, b.RegularAt z)
    (hφ : ∀ s, ContDiff ℝ ∞ (φ s)) (hψ : ∀ s, ContDiff ℝ ∞ (ψ s))
    (hq : ∀ s z, FromGraph.Evolution e t a y b (q s) (r s) (φ s) (X s z))
    (hr : ∀ s z, Equations e t b (r s) (ψ s) (X s z))
    (B : (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ α : List κ, α.length ≤ N → ∀ s,
      let v := column e α (q s) (r s) (φ s) (ψ s)
      Integrable (fun z => B (v (X s z)) (directional e t v (X s z))) m ∧
      Slice.weight P d α.length (α.count t) s ^ 2 *
        (∫ z, |B (v (X s z)) (directional e t v (X s z))| ∂m) ≤
          L * P.μ s ^ (-1/2 : ℝ) * P.F s ^ 2 := by
  obtain ⟨L,hL,hrate⟩ := ValueRate.from_evolution data hU hKU hs hφ hψ hq hr
  refine ⟨‖B‖ * L, mul_nonneg (norm_nonneg B) hL, ?_⟩
  intro α hn s v
  have hv : ContDiff ℝ ∞ v := Composition.smooth e α (values_smooth (h.field s) (h.position s))
  have hd : ContDiff ℝ ∞ (directional e t v) := Composition.smooth e [t] hv
  obtain ⟨hi,hi'⟩ := bilinear (m := m) B (hv.continuous.comp (h.chart s))
    (hd.continuous.comp (h.chart s))
  have hprod := mul_le_mul (value_bound h α hn s) (hrate α hn s)
    (mul_nonneg (Slice.positive _ _ _ _ _).le (Real.sqrt_nonneg _)) (P.nonneg s)
  refine ⟨hi, (mul_le_mul_of_nonneg_left hi' (sq_nonneg _)).trans ?_⟩
  have hc := mul_le_mul_of_nonneg_left hprod (norm_nonneg B)
  change Slice.weight P d α.length (α.count t) s ^ 2 *
    (‖B‖ * (Exchange.size m 1 (v ∘ X s) * Exchange.size m 1 (directional e t v ∘ X s))) ≤ _
  convert hc using 1
  · unfold v column Function.comp
    ring
  · ring

end
end Cusp.ValuePair
