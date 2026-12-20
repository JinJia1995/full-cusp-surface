import CutoffCompare

/-!
# The cutoff remainder on two collars

Outside the two collars the cutoff is one. On either collar the omitted
density is at most the original nonnegative density. The sum of the two
collar integrals therefore suffices even if the collars intersect.
-/

namespace Cusp.StripNorm

open MeasureTheory Set Frame Slice

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω}
  {L R : Set Ω} {χ : Ω → ℝ}

/-- Bound the omitted density by the sum of two restricted integrals.
The intersection contributes a second nonnegative copy on the right. -/
theorem collar_estimate {p : Ω → ℝ} (hp : ∀ z, 0 ≤ p z) (ip : Integrable p m)
    (io : Integrable (fun z => (1 - χ z ^ 2) * p z) m)
    (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hoff : ∀ z, z ∉ L ∪ R → χ z = 1) :
    (∫ z, (1 - χ z ^ 2) * p z ∂m) ≤ (∫ z in L, p z ∂m) + (∫ z in R, p z ∂m) := by
  have il := ip.indicator hL
  have ir := ip.indicator hR
  rw [← integral_indicator hL, ← integral_indicator hR, ← integral_add' il ir]
  apply integral_mono io (il.add ir)
  intro z
  change (1 - χ z ^ 2) * p z ≤ L.indicator p z + R.indicator p z
  have hb : (1 - χ z ^ 2) * p z ≤ p z :=
    mul_le_of_le_one_left (hp z) (sub_le_self _ (sq_nonneg _))
  by_cases hl : z ∈ L
  · rw [indicator_of_mem hl]
    by_cases hr : z ∈ R
    · rw [indicator_of_mem hr]
      exact hb.trans (le_add_of_nonneg_right (hp z))
    · rw [indicator_of_not_mem hr, add_zero]
      exact hb
  · rw [indicator_of_not_mem hl, zero_add]
    by_cases hr : z ∈ R
    · rw [indicator_of_mem hr]
      exact hb
    · have hz : z ∉ L ∪ R := fun h => h.elim hl hr
      simp [hoff z hz, indicator_of_not_mem hr]

namespace Energy

variable {ι κ D E T : Type*} [Fintype ι] [DecidableEq κ] [Fintype κ]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]
  {P : Family T Ω} {d N : ℕ} {e : κ → D} {t : κ}
  {X : T → Ω → D} {u : T → D → Q ι E} {φ : T → D → ℝ} {ε : ℝ}

/-- The collar hypothesis used by the integrated comparison follows
from the full strip density on the left and right collars. -/
theorem collar (h : Energy m P d N e t X u φ) (s : T) (cχ : Continuous χ)
    (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hoff : ∀ z, z ∉ L ∪ R → χ z = 1)
    (hε : (∫ z in L, fullDensity P d N e t X u φ s z ∂m) +
      (∫ z in R, fullDensity P d N e t X u φ s z ∂m) ≤ ε ^ 2) :
    (∫ z, outside χ P d N e t X u φ s z ∂m) ≤ ε ^ 2 := by
  have ip := Cusp.Spatial.integrable_slice m (h.full_cont s)
  have io : Integrable (outside χ P d N e t X u φ s) m :=
    Cusp.Spatial.integrable_slice m ((continuous_const.sub (cχ.pow 2)).mul (h.full_cont s))
  exact (collar_estimate (full_nonneg s) ip io hL hR hoff).trans hε

end Energy
end Cusp.StripNorm
