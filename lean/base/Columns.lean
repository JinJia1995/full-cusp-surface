import Indexing
import FaadiBruno

/-!
# Uniform gain for the transverse columns

The two control hypotheses concern the differences of the value equations
after exchanging one time derivative for the direction y. Their continuous
majorants may depend on the slice. The final constant is uniform over the
family, including slices where the minimum spacing is arbitrarily small.
-/

namespace Cusp.Columns

open MeasureTheory Exchange Weights
open scoped ContDiff

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Smooth scalar fields remain smooth under the ordered derivatives. -/
theorem smooth_mixed (e : ι → E) (β : List ι) {q : E → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (Chain.mixed e β q) := by
  rw [Chain.scalar_mixed]
  induction β generalizing q with
  | nil => exact hq
  | cons i β ih => exact ih ((Commutator.smooth_rules e).stable i hq)

variable {T Ω : Type*} [TopologicalSpace Ω] {e : ι → E} {t y : ι} {α : List ι}

/-- V is used only as a continuous multiplier on the slice. The mixed
derivatives fall on U and Φ. -/
theorem continuous_columns {g r : Graph E} {X : Ω → E}
    (hg : Values e t g) (hr : Values e t r) (y : ι) (α : List ι)
    (hX : Continuous X) (hv : Continuous (g.V ∘ X)) :
    Continuous (w e y α g r ∘ X) ∧ Continuous (k e y α g r ∘ X) ∧
    Continuous (Y e y α g r ∘ X) := by
  have hw : Continuous (w e y α g r ∘ X) :=
    (smooth_mixed e (y :: α) (hg.smoothU.sub hr.smoothU)).continuous.comp hX
  have hk : Continuous (k e y α g r ∘ X) :=
    (smooth_mixed e (y :: α) (hg.smoothΦ.sub hr.smoothΦ)).continuous.comp hX
  exact ⟨hw, hk, hw.sub (hv.mul hk)⟩

variable [DecidableEq ι] [MeasurableSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
  {m : Measure Ω} [IsFiniteMeasure m] {P : Slice.Family T Ω}
  {g r : T → Graph E} {X : T → Ω → E} {d : ℕ} {L : ℝ}

/-- Section 8. Both product bounds at the exchanged list come from
`Slice.Control`. We derive integrability of all three weighted squares
from smoothness of the value fields and compactness of the slice. -/
theorem gain
    (hg : ∀ s, Values e t (g s)) (hr : ∀ s, Values e t (r s))
    (ht : t ∈ α) (hy : y ≠ t) (hd : 2 ≤ d) (hN : 2 * s₀ d ≤ (α.length : ℝ))
    (hX : ∀ s, Continuous (X s)) (hJ : ∀ s, (g s).J ∘ X s = P.J s)
    (hv : ∀ s, Continuous ((g s).V ∘ X s))
    (hL : 0 ≤ L) (hV : ∀ s z, ‖(g s).V (X s z)‖ ≤ L)
    (hU : Slice.Control m P
      (Slice.weight P d (shift t y α).length ((shift t y α).count t))
      (fun s z => Chain.mixed e (shift t y α) ((g s).state - (r s).state) (X s z)))
    (hΦ : Slice.Control m P
      (Slice.weight P d (shift t y α).length ((shift t y α).count t))
      (fun s z => Chain.mixed e (shift t y α) ((g s).speed - (r s).speed) (X s z))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s,
      Slice.weight P d α.length (α.count t) s *
        size m (P.J s) (w e y α (g s) (r s) ∘ X s) ≤ C * P.μ s ^ (3/10 : ℝ) * P.F s ∧
      Slice.weight P d α.length (α.count t) s *
        size m (P.J s) (k e y α (g s) (r s) ∘ X s) ≤ C * P.μ s ^ (3/10 : ℝ) * P.F s ∧
      Slice.weight P d α.length (α.count t) s *
        size m (P.J s) (Y e y α (g s) (r s) ∘ X s) ≤ C * P.μ s ^ (3/10 : ℝ) * P.F s := by
  have cont := fun s => continuous_columns (hg s) (hr s) y α (hX s) (hv s)
  have hw := fun s =>
    (Slice.positive P d (shift t y α).length ((shift t y α).count t) s).le
  obtain ⟨B, hB, hstate⟩ := hU.estimate hw (fun s => by
    have he := (column_identity (hg s) (hr s) ht y).1
    simp only [Chain.scalar_mixed, ← he]
    exact (cont s).1)
  obtain ⟨D, hD, hspeed⟩ := hΦ.estimate hw (fun s => by
    have he := (column_identity (hg s) (hr s) ht y).2.1
    simp only [Chain.scalar_mixed, ← he]
    exact (cont s).2.1)
  let A := B + D
  have hA : 0 ≤ A := add_nonneg hB hD
  let C := 2 * (A + L * A)
  have hAC : A ≤ C := by
    dsimp [C]
    linarith only [hA, mul_nonneg hL hA]
  refine ⟨C, hA.trans hAC, ?_⟩
  intro s
  have hj : Continuous ((g s).J ∘ X s) := by rw [hJ]; exact P.cont s
  have hj' : ∀ᵐ z ∂m, 0 ≤ (g s).J (X s z) := by
    apply Filter.Eventually.of_forall
    intro z
    change 0 ≤ ((g s).J ∘ X s) z
    rw [hJ s]
    exact (P.pos s).le.trans (P.lo s z)
  obtain ⟨cw, ck, cY⟩ := cont s
  have hb := (hstate s).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hD) (P.nonneg s))
  have hd' := (hspeed s).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB) (P.nonneg s))
  rw [← hJ s] at hb hd'
  have h := Exchange.Y_gain (m := m) (F := A * P.F s) (X s) (hg s) (hr s)
    ht hy (P.pos s) hd hN hj' hL (Filter.Eventually.of_forall (hV s))
    (Slice.int_sq m hj cw) (Slice.int_sq m hj ck) (Slice.int_sq m hj cY) hb hd'
  rw [hJ s] at h
  have hcommon : P.μ s ^ (3/10 : ℝ) * (A * P.F s) ≤ C * P.μ s ^ (3/10 : ℝ) * P.F s := by
    rw [← mul_assoc, mul_comm _ A]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAC
      (Real.rpow_nonneg (P.pos s).le _)) (P.nonneg s)
  refine ⟨h.1.trans hcommon, h.2.1.trans hcommon, h.2.2.trans_eq ?_⟩
  dsimp [C]
  ring

end Cusp.Columns

