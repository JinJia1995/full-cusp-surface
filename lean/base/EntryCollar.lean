import Collar

/-!
# The entrance and collar estimates from ordinary derivative squares

Only the part of the strip being integrated needs a fixed lower
bound j for J. The extra factor 1 / j comes from the last slope
square. There is no loss involving the minimum on the whole strip.
-/
namespace Cusp.StripNorm
open MeasureTheory Slice Weights Chain Frame Equivalence
open scoped ContDiff Topology
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {κ D Ω T : Type*} [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [TopologicalSpace Ω] [MeasurableSpace Ω]
  {m : Measure Ω} {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u q r : T → D → Q ι E} {f φ ψ : T → D → ℝ}
  [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
variable {j ε : ℝ} {S left right : Set Ω}

def plain (N : ℕ) (e : κ → D) (X : T → Ω → D) (u : T → D → Q ι E)
    (f : T → D → ℝ) (s : T) (z : Ω) : ℝ :=
  ∑ α ∈ words κ N, (base (mixed e α (u s) (X s z)) (mixed e α (f s) (X s z)) +
    state (mixed e α (u s) (X s z)))

omit [NormedSpace ℝ E] in
theorem density_plain {n : ℕ} (w : Q ι E) (p : ℝ) {J : ℝ}
    (hj : 0 < j) (h : j ≤ J) (hi : J ≤ 1) :
    density N n J w p ≤ (1 + 1/j) * (base w p + state w) := by
  have h0 := add_nonneg (base_nonneg w p) (state_nonneg w)
  have hk : Equivalence.sq w.2.1.2 ≤ base w p + state w := by
    unfold base
    exact (le_add_of_nonneg_left (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (sq_nonneg _))).trans (le_add_of_nonneg_right (state_nonneg _))
  unfold density
  rw [add_mul, one_mul]
  refine add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (state_nonneg w) hi)) ?_
  split
  · rw [one_div, inv_mul_eq_div]
    exact div_le_div₀ h0 hk hj h
  · exact mul_nonneg (one_div_nonneg.mpr hj.le) h0

omit [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem full_plain (s : T) (z : Ω) (hj : 0 < j) (h : j ≤ P.J s z) :
    fullDensity P d N e t X u f s z ≤ (1 + 1/j) * plain N e X u f s z := by
  unfold fullDensity plain
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun α _ => ?_
  have hw : Slice.weight P d α.length (α.count t) s ≤ 1 :=
    Real.rpow_le_one (P.pos s).le (P.small s) (b_nonneg _ _ _)
  have hw2 : Slice.weight P d α.length (α.count t) s ^ 2 ≤ 1 :=
    (pow_le_pow_left₀ (Slice.positive _ _ _ _ _).le hw 2).trans_eq (one_pow 2)
  exact (mul_le_of_le_one_left (Energy.term_pos s z) hw2).trans
    (density_plain _ _ hj h (P.hi s z))

namespace Energy
variable (h : Energy m P d N e t X u f)
include h

omit [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m] in
theorem plain_cont (s : T) : Continuous (plain N e X u f s) := by
  refine continuous_finset_sum _ fun α _ => ?_
  have hu := h.continuous α s
  have hf := (Composition.smooth e α (h.position s)).continuous.comp (h.chart s)
  exact ((((hu.fst.norm.pow 2).add (hf.pow 2)).add (hu.snd.fst.fst.pow 2)).add
    (array_cont hu.snd.fst.snd)).add
    ((hu.snd.snd.fst.norm.pow 2).add (array_cont hu.snd.snd.snd))

theorem regular_part (s : T) (hS : MeasurableSet S) (hj : 0 < j)
    (hl : ∀ z ∈ S, j ≤ P.J s z) :
    (∫ z in S, fullDensity P d N e t X u f s z ∂m) ≤
      (1 + 1/j) * ∫ z in S, plain N e X u f s z ∂m := by
  rw [← integral_const_mul]
  exact setIntegral_mono_on (Cusp.Spatial.integrable_slice m (h.full_cont s)).integrableOn
    ((Cusp.Spatial.integrable_slice m (h.plain_cont s)).const_mul _).integrableOn hS
    (fun z hz => full_plain s z hj (hl z hz))

theorem entrance (s : T) (hj : 0 < j) (hl : ∀ z, j ≤ P.J s z)
    (he : (1 + 1/j) * (∫ z, plain N e X u f s z ∂m) ≤ ε ^ 2) :
    P.F s ^ 2 ≤ ε ^ 2 := by
  have hr := h.regular_part s MeasurableSet.univ hj (fun z _ => hl z)
  rw [MeasureTheory.setIntegral_univ, MeasureTheory.setIntegral_univ, ← h.full_identity s] at hr
  exact hr.trans he

theorem collars (s : T) (hL : MeasurableSet left) (hR : MeasurableSet right)
    (hj : 0 < j) (hl : ∀ z ∈ left ∪ right, j ≤ P.J s z)
    (he : (1 + 1/j) * ((∫ z in left, plain N e X u f s z ∂m) +
        (∫ z in right, plain N e X u f s z ∂m)) ≤ ε ^ 2) :
    (∫ z in left, fullDensity P d N e t X u f s z ∂m) +
      (∫ z in right, fullDensity P d N e t X u f s z ∂m) ≤ ε ^ 2 := by
  rw [mul_add] at he
  exact (add_le_add (h.regular_part s hL hj (fun z hz => hl z (Or.inl hz)))
    (h.regular_part s hR hj (fun z hz => hl z (Or.inr hz)))).trans he

end Energy
end
end Cusp.StripNorm
