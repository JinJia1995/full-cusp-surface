import SobolevData

/-!
# Weak derivatives vanish outside the original support

At a point strictly outside the support interval, each sufficiently
small mollification vanishes in a neighborhood. All its spatial
derivatives vanish there. Almost everywhere convergence identifies
their limits, and the two bounding hyperplanes have volume zero.
-/
namespace Cusp.Cartesian
open Filter MeasureTheory Strip Chain
open scoped Topology

variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {N : ℕ} {period : Fin n → ℝ} {P D₀ : ℝ}
  {J : List (Fin (n+1)) → Point n → E}

omit [FiniteDimensional ℝ E] in
theorem mixed_outside {x : Point n} (α : List (Fin (n+1))) {u : Point n → E}
    (h : u =ᶠ[𝓝 x] fun _ => 0) :
    mixed (fun j : Fin (n+1) => (Pi.single j 1 : Point n)) α u x = 0 := by
  induction α generalizing u with
  | nil => exact h.eq_of_nhds
  | cons i α ih =>
    rw [mixed_cons]
    apply ih
    filter_upwards [h.fderiv (𝕜 := ℝ)] with z hz
    rw [directional,hz,fderiv_const]
    rfl

theorem WeakPerturbation.outside_derivative (data : WeakPerturbation N period P D₀ J)
    (α : List (Fin (n+1))) (hα : α.length ≤ N+1) :
    ∀ᵐ x ∂volume, D₀ ≤ |x 0-P| → J α x = 0 := by
  have face (b : ℝ) : ∀ᵐ x : Point n ∂volume, x 0 ≠ b :=
    Measure.ae_eval_ne (fun _ : Fin (n+1) => (volume : Measure ℝ)) 0 b
  have cont : Continuous (fun y : Point n => |y 0-P|) :=
    ((continuous_apply 0).sub continuous_const).abs
  filter_upwards [mollify_ae zero_lt_one (data.local_integrable α hα),
    face (P-D₀),face (P+D₀)] with x conv left right
  intro far
  have strict : D₀ < |x 0-P| := by
    refine lt_of_le_of_ne far ?_
    intro eq
    rcases le_total (x 0-P) 0 with neg | pos
    · rw [abs_of_nonpos neg] at eq
      exact left (by linarith only [eq])
    · rw [abs_of_nonneg pos] at eq
      exact right (by linarith only [eq])
  refine tendsto_nhds_unique_of_eventuallyEq conv tendsto_const_nhds ?_
  filter_upwards [(radius_tends_to_zero n zero_lt_one).eventually_lt_const
    (sub_pos.mpr strict)] with i hi
  rw [← data.mixed_mollify zero_lt_one i α hα]
  apply mixed_outside
  have gap : D₀ + (smoothingBump n zero_lt_one i).rOut < |x 0-P| :=
    by linarith only [hi]
  filter_upwards [(cont.tendsto x).eventually (lt_mem_nhds gap)] with y hy
  exact mollify_support zero_lt_one i data.outside y hy.le

end Cusp.Cartesian
