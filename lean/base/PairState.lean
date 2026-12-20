import OtherRows
import PolarSum

/-!
# Pairing the central source with the perpendicular column

The same weight multiplies both factors in the square sum. Applying
Cauchy–Schwarz to the derivative words gives one auxiliary function
whose squared integral is the central source integral times R².
The signed remainder enters only after summation.
-/

namespace Cusp.StripNorm
open Set MeasureTheory LowTest
noncomputable section

variable {Ω κ E : Type*} [Fintype κ] [DecidableEq κ] [NormedAddCommGroup E]

def coreValue (center : Set Ω) (d N : ℕ) (t : κ) (ρ : ℝ) (q : Ω → List κ → E) (z : Ω) :=
  center.indicator (fun w => Orders.weighted (lowWords κ N) (lowPower d t) ρ
    (fun α => ‖q w α‖ ^ 2)) z

variable {center : Set Ω} {d N : ℕ} {t : κ} {ρ R : ℝ} {q : Ω → List κ → E}

theorem coreValue_nonneg (hρ : 0 < ρ) (z : Ω) : 0 ≤ coreValue center d N t ρ q z :=
  Set.indicator_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Real.rpow_nonneg hρ.le _) (sq_nonneg _)) z

theorem coreValue_eq (center : Set Ω) (d N : ℕ) (t : κ) (ρ : ℝ)
    (q : Ω → List κ → E) (z : Ω) :
    coreValue center d N t ρ q z = Orders.weighted (lowWords κ N) (lowPower d t) ρ
      (fun α => center.indicator (fun w => ‖q w α‖ ^ 2) z) := by
  by_cases hz : z ∈ center
  · simp only [coreValue, indicator_of_mem hz]
  · simp only [coreValue, Orders.weighted, indicator_of_not_mem hz, mul_zero, Finset.sum_const_zero]

variable {T : Type*} [TopologicalSpace T] [NormedSpace ℝ E] {f : Coercive.Family T E}
  {v : Ω → Columns f (List κ)} {g rest : Ω → List κ → ℝ}

theorem core_cross (hρ : 0 < ρ) (hR : 0 ≤ R) (z : Ω)
    (hp : ∀ α : List κ, α.length < N →
      g z α ≤ Real.sqrt ((v z).p.x2 ((v z).Z α)) *
        (R * Real.sqrt (center.indicator (fun w => ‖q w α‖ ^ 2) z)) + rest z α) :
    Orders.weighted (lowWords κ N) (lowPower d t) ρ (g z) ≤
      (v z).x (lowWords κ N) (lowPower d t) ρ * (R * Real.sqrt (coreValue center d N t ρ q z)) +
        Orders.weighted (lowWords κ N) (lowPower d t) ρ (rest z) := by
  let U := fun α => (v z).p.x2 ((v z).Z α)
  let V := fun α => center.indicator (fun w => ‖q w α‖ ^ 2) z
  have hc := Columns.weighted_cross (lowWords κ N) (lowPower d t) ρ hρ.le
    (u := U) (w := V) (fun _ => (v z).p.x2_nonneg _)
    (fun _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  rw [coreValue_eq, mul_left_comm]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hc hR) le_rfl)
  unfold Orders.weighted
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α ha => ?_
  refine (mul_le_mul_of_nonneg_left (hp α (mem_lowWords.mp ha))
    (Real.rpow_nonneg hρ.le _)).trans_eq ?_
  unfold U V
  ring

variable [MeasurableSpace Ω] {m : Measure Ω} {A G U₁ W₁ C : ℝ}

theorem state_of_core (hρ : 0 < ρ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hG : R ^ 2 * C ≤ G)
    (hU : 0 ≤ U₁)
    (hp : ∀ z (α : List κ), α.length < N →
      g z α ≤ Real.sqrt ((v z).p.x2 ((v z).Z α)) *
        (R * Real.sqrt (center.indicator (fun w => ‖q w α‖ ^ 2) z)) + rest z α)
    (hi : Integrable (coreValue center d N t ρ q) m)
    (hq : (∫ z, coreValue center d N t ρ q z ∂m) ≤
      C * ((∫ z, ((v z).x (lowWords κ N) (lowPower d t) ρ)^2 ∂m) +
        (∫ z, ((v z).y (lowWords κ N) (lowPower d t) ρ)^2 ∂m) + U₁))
    (hir : Integrable (fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ (rest z)) m)
    (hrest : (∫ z, Orders.weighted (lowWords κ N) (lowPower d t) ρ (rest z) ∂m) ≤ W₁) :
    Nonempty (StateSources m d N t ρ A G U₁ W₁ v g) := by
  let u := fun z => R * Real.sqrt (coreValue center d N t ρ q z)
  have hu : (fun z => u z ^ 2) = fun z => R ^ 2 * coreValue center d N t ρ q z := by
    funext z
    unfold u
    rw [mul_pow, Real.sq_sqrt (coreValue_nonneg hρ z)]
  refine ⟨⟨u,fun z => Orders.weighted (lowWords κ N) (lowPower d t) ρ (rest z),
    ?_,?_,hir,?_,hrest⟩⟩
  · intro z
    refine (core_cross (t := t) (d := d) hρ hR z (hp z)).trans ?_
    exact add_le_add (le_add_of_nonneg_left (mul_nonneg hA
      (add_nonneg (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))) le_rfl
  · rw [hu]
    exact hi.const_mul _
  · rw [hu, integral_const_mul]
    refine (mul_le_mul_of_nonneg_left hq (sq_nonneg R)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hG (add_nonneg
      (add_nonneg (integral_nonneg (fun _ => sq_nonneg _))
        (integral_nonneg (fun _ => sq_nonneg _))) hU)

end
end Cusp.StripNorm
