import CellPeriodicTrace

/-!
# The initial trace on the entire covering space

A single null set suffices for all integer translates of the cell.
On its longitudinal exterior the prescribed perturbation vanishes,
and the solution has the prescribed background trace.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Set Strip
open scoped ContDiff Topology
noncomputable section

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

variable {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J J' : List (Fin (n+1)) → Point n → E}

omit [FiniteDimensional ℝ E] in
theorem WeakPerturbation.cylinder_trace (data : WeakPerturbation N period P D₀ J)
    (hp : ∀ j, 0 < period j) (a b : Point n)
    (width : ∀ j : Fin n, b j.succ - a j.succ = period j)
    (left : a 0 < P-D₀) (right : P+D₀ < b 0) (f : ℝ → E) (V : Space n → E)
    (per : ∀ j, Function.Periodic V (period j • e (some j.succ)))
    (out : ∀ x, time n x = 0 → D₀ ≤ |longitudinal n x-P| → V x = (f ∘ longitudinal n) x)
    (cell : ∀ᵐ z ∂Cell.cellVolume a b, V (spatial n z.val) = f (z.val 0) + J [] z.val) :
    ∀ᵐ x ∂volume, V (spatial n x) = f (x 0) + J [] x := by
  refine periodic_trace hp a b width (fun x => V (spatial n x))
    (fun x => f (x 0) + J [] x) ?_ ?_ ?_ cell
  · intro j
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [map_add,map_smul,spatial_single]
    exact per j _
  · intro j
    filter_upwards [data.periodic j] with x hx
    simp only [hx,Pi.add_apply,Pi.smul_apply,Pi.single_eq_of_ne (Ne.symm (Fin.succ_ne_zero j)),
      smul_zero,add_zero]
  · filter_upwards [data.outside] with x hx
    intro h
    have far : D₀ ≤ |x 0-P| := by
      apply le_of_not_gt
      intro hs
      obtain ⟨lo,up⟩ := abs_lt.mp hs
      exact h ⟨by linarith only [left,lo],by linarith only [right,up]⟩
    rw [hx far,add_zero]
    exact out (spatial n x) rfl far

end
end Cusp.Cartesian
