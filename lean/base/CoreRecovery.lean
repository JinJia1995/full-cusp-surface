import PairCore
import UniformTest

/-!
# Unweighted recovery on the central strip

The low order column comparison recovers v and w from Z, Y and k.
The square of k is already part of the base energy. Adding the other
base squares therefore controls the full field without dividing by
the spacing. The resulting constant is the same for every word.
-/

namespace Cusp.StripNorm
open Chain Frame Column Equivalence

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M H : ℝ}

theorem core_column {c : Coeff ι E} {δ : ℝ} {A : LocalEnergy.Form E}
    (hb : Bounds c δ M) (hδ : 0 < δ) (hl : Lower c δ)
    (hm : 1 ≤ H) (hf : ∀ v, Compare H (A v v) (‖v‖ ^ 2))
    (w : Q ι E) (p : ℝ) (hv : c.ℓ (column w).v = 0) :
    ‖w‖ ^ 2 ≤ H * ((2 * M + 1) * M * (2 * M + 1)) *
      (A (c.Z (column w)) (c.Z (column w)) + TransportFlux.square c (column w) A +
        base w p) := by
  let u := column w
  have hy : Compare H (TransportFlux.square c u A) (sq (c.Y u)) :=
    Compare.sum hm (fun i => hf (c.Y u i))
  have hz := hf (c.Z u)
  have hzy : Compare H (A (c.Z u) (c.Z u) + TransportFlux.square c u A)
      (‖c.Z u‖ ^ 2 + sq (c.Y u)) := by
    refine ⟨hm, ?_, ?_⟩
    · rw [mul_add]
      exact add_le_add hz.forward hy.forward
    · rw [mul_add]
      exact add_le_add hz.reverse hy.reverse
  have hlow := equivlow (u := u) hb hδ hl hv
  let other := ‖w.1‖ ^ 2 + p ^ 2 + w.2.1.1 ^ 2
  have ho : 0 ≤ other := add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hk : base w p = Equivalence.sq u.k + other := add_comm other (Equivalence.sq u.k)
  have hc := ((hzy.add (sq_nonnegative u.k)).trans hlow).add ho
  have hraw : ‖w‖ ^ 2 ≤ state w + base w p := by
    rw [add_comm]
    simpa only [density, if_neg Nat.zero_ne_one, one_mul, add_zero] using
      (full_sq (N := 1) (n := 0) w p zero_le_one le_rfl)
  refine hraw.trans ?_
  rw [hk, ← add_assoc (state w), ← add_assoc _ (Equivalence.sq u.k)]
  exact hc.reverse

variable {κ D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [DecidableEq ι]
  {b : Normal.Symbols ι E} {S : Q ι E → LocalEnergy.Form E} {K : Set (Q ι E)}

theorem UniformTest.core_recovery (h : UniformTest b S K M H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {e : κ → D} {t a : κ} {y : ι → κ} {q r : D → Q ι E}
      {φ : D → ℝ} {l : D →L[ℝ] ℝ} {U : D → E} {A : E → E →L[ℝ] E} {U₀ : E} {x : D},
      AtPoint e t a y b q r φ l U A U₀ S x → q x ∈ K → (q x).2.1.1 ≤ 1 →
      ∀ (α : List κ) (p : ℝ), ‖mixed e α (q-r) x‖ ^ 2 ≤
        B * (zyField e b q r S α x + base (mixed e α (q-r) x) p) := by
  have hm := zero_le_one.trans h.major
  have hh := zero_le_one.trans h.metric
  refine ⟨H * ((2 * M + 1) * M * (2 * M + 1)), by positivity, ?_⟩
  intro e t a y q r φ l U A U₀ x hp hk hi α p
  obtain ⟨δ, hδ, hb⟩ := h.estimates
  obtain ⟨hc, hl⟩ := hb _ hk hp.positive.le hi
  have hv := (hp.chart.columns hp.graph hp.ref hp.positive.ne' α).1
  exact core_column hc hδ hl h.metric (h.form _ hk) (mixed e α (q-r) x) p hv

end Cusp.StripNorm
