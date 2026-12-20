import Hit

/-!
# A principal product after recovering a normal derivative

The list β already contains N - 1 derivatives. Prepending l can increase
its time count by at most one. When the coefficient supplies √J, this
change of weight is the only possible loss. A spatial derivative on a
component controlled without J has no loss at all.
-/

namespace Cusp.Composition
open MeasureTheory Slice Chain Weights
open scoped ContDiff

variable {T Ω ι : Type*} [TopologicalSpace Ω] [DecidableEq ι]
  {P : Family T Ω} {d N p : ℕ} {t l : ι} {β : List ι}

/-- The positive part in the exponent permits the same comparison
both above and below the threshold where the weight starts to vary. -/
theorem normal_ratio (P : Family T Ω) (d N : ℕ) (l : ι) (hp : β.count t ≤ p) (s : T) :
    Selection.adjusted P d N p (-3/10) s ≤
      Slice.weight P d N ((l :: β).count t) s := by
  have hcount : (l :: β).count t ≤ p + 1 := by
    by_cases h : l = t
    · subst l
      rw [List.count_cons_self]
      exact Nat.add_le_add_right hp 1
    · rw [List.count_cons_of_ne h]
      exact hp.trans (Nat.le_succ _)
  have hle : ((l :: β).count t : ℝ) ≤ (p : ℝ) + 1 := by exact_mod_cast hcount
  unfold Selection.adjusted Slice.weight ρ
  rw [← Real.rpow_sub (P.pos s)]
  apply Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
  exact (b_mono (s₀ d) le_rfl hle).trans (by linarith only [(exchange_cost (s₀ d) N p).2])

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace Ω]
  {m : Measure Ω} {e : ι → E} {X : T → Ω → E} {q r : T → E → F}
  {K : Set F} {C B : ℝ} {A : F → ℝ}

/-- The second alternative can be estimated at the original weight.
The direction l is spatial, so the time count does not increase. -/
theorem normal_flat {a u : T → Ω → ℝ}
    (hp : β.count t ≤ p) (hl : l ≠ t) (hB : 0 ≤ B) (ha : ∀ s z, ‖a s z‖ ≤ B)
    (hu : Control m (Selection.flat P) (Slice.weight P d N ((l :: β).count t)) u) :
    Control m (Selection.flat P) (Slice.weight P d N p) (fun s z => a s z * u s z) := by
  rw [List.count_cons_of_ne hl] at hu
  have hw (s : T) : Slice.weight P d N p s ≤ Slice.weight P d N (β.count t) s :=
    Real.rpow_le_rpow_of_exponent_ge (P.pos s) (P.small s)
      (b_mono (s₀ d) le_rfl (Nat.cast_le.mpr hp))
  refine (hu.relax hw).scale hB ?_
  intro s z
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (ha s z) (norm_nonneg _)

variable [CompactSpace Ω] [BorelSpace Ω] [IsFiniteMeasure m]

/-- Bound a single product in the recovered equation. The first case
uses the projected state energy from Data. The second uses an unweighted
component estimate, for instance for a derivative of the geometry. -/
theorem Data.normal_term (h : Data m P d N e t X q r K C)
    (hA : ContDiff ℝ ∞ A) (Z : F →L[ℝ] ℝ) (hβ : β.length + 1 = N)
    (hp : β.count t ≤ p) (hB : 0 ≤ B)
    (hcase : (∀ s x, ‖A (q s (X s x))‖ ≤ B * Real.sqrt (P.J s x)) ∨
      (l ≠ t ∧ (∀ s x, ‖A (q s (X s x))‖ ≤ B) ∧
        Control m (Selection.flat P) (Slice.weight P d N ((l :: β).count t))
          (fun s x => mixed e (l :: β) ((Z ∘ q s) - (Z ∘ r s)) (X s x)))) :
    Control m (Selection.flat P) (Selection.adjusted P d N p (-3/10))
      (fun s x => A (q s (X s x)) * mixed e (l :: β) ((Z ∘ q s) - (Z ∘ r s)) (X s x)) := by
  rcases hcase with ha | ⟨hl, ha, hu⟩
  · have hlen : (l :: β).length = N := hβ
    have hv := h.projected_control Z hlen.le
    rw [hlen] at hv
    refine hit_transfer (a := fun s x => A (q s (X s x))) (R := fun _ => 1)
      hv ?_ ?_ hB (fun s => (Selection.adjusted_pos _ _ _ _ _ s).le)
      (fun s => (Slice.positive _ _ _ _ s).le) (fun _ => zero_lt_one) ?_ ?_
    · intro s
      exact (smooth e _ ((Z.contDiff.comp (h.state s)).sub
        (Z.contDiff.comp (h.ref s)))).continuous.comp (h.cont s)
    · intro s
      exact (hA.comp (h.state s)).continuous.comp (h.cont s)
    · intro s
      rw [one_mul]
      exact normal_ratio P d N l hp s
    · intro s x
      rw [div_one]
      exact ha s x
  · refine (normal_flat (a := fun s x => A (q s (X s x))) hp hl hB ha hu).relax ?_
    intro s
    rw [Selection.adjusted, div_le_iff₀ (Real.rpow_pos_of_pos (P.pos s) _)]
    apply le_mul_of_one_le_right (Slice.positive P d N p s).le
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge
      (P.pos s) (P.small s) (show (-3/10 : ℝ) ≤ 0 by norm_num)

end Cusp.Composition
