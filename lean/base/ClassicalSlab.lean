import SlabSystem

/-!
# Classical solutions on a closed time interval

No extension of the equation to negative times is part of the definition.
The derivative bound is local in the longitudinal coordinate and may
depend on the interval. At the initial time only continuity is required.
-/
namespace Cusp.Cartesian
open Set Chain SimpleWave
open scoped ContDiff

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure ClassicalSlab (period : Fin n → ℝ) (A : E → E →L[ℝ] E)
    (D : Fin n → E → E →L[ℝ] E) (H : Set E) (s b : ℝ) (U : Space n → E) : Prop where
  per : ∀ i, Function.Periodic U (period i • e (some i.succ))
  states : ∀ x, time n x ∈ Icc s b → U x ∈ H
  cont : ContinuousOn U {x | time n x ∈ Icc s b}
  pde : ∀ x, time n x ∈ Ioc s b → ContDiffAt ℝ 1 U x ∧ equation A D U x
  bounded : ∀ a : ℝ, 0 < a → ∃ L : ℝ, 0 ≤ L ∧ ∀ t ∈ Ioc s b,
    ∀ z ∈ Icc (lower a) (upper a period), ∀ j : Fin (n+1),
      ‖directional e (some j) U (Axes.origin e none t + spatial n z)‖ ≤ L

theorem ClassicalSlab.enlarge {period : Fin n → ℝ} {A : E → E →L[ℝ] E}
    {D : Fin n → E → E →L[ℝ] E} {H J : Set E} {s b : ℝ} {U : Space n → E}
    (h : ClassicalSlab period A D H s b U) (sub : H ⊆ J) :
    ClassicalSlab period A D J s b U :=
  ⟨h.per,fun x hx => sub (h.states x hx),h.cont,h.pde,h.bounded⟩

end Cusp.Cartesian
