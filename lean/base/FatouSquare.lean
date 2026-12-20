import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-!
# Strong L² convergence from an upper bound on the limiting energy

The triangle inequality gives
  ‖u − f‖² ≤ 2‖u‖² + 2‖f‖².
Subtract the left side from the right and truncate the difference at
its pointwise limit 4‖f‖². Dominated convergence gives a lower bound
for the integral of the untruncated difference. The upper bound on the
energy then forces the integral of ‖u − f‖² to tend to zero.
-/
namespace Cusp.Cartesian
open MeasureTheory Filter
open scoped Topology

theorem fatou_square {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (u : ℕ → X → E) (f : X → E)
    (hu : ∀ i, MemLp (u i) 2 μ) (hf : MemLp f 2 μ)
    (point : ∀ᵐ x ∂μ, Tendsto (fun i => u i x) atTop (𝓝 (f x)))
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x, ‖u i x‖^2 ∂μ) ≤ (∫ x, ‖f x‖^2 ∂μ) + ε) :
    Tendsto (fun i => ∫ x, ‖u i x - f x‖^2 ∂μ) atTop (𝓝 0) := by
  let G := fun i x => 2 * ‖u i x‖^2 + 2 * ‖f x‖^2 - ‖u i x - f x‖^2
  let H := fun x => 4 * ‖f x‖^2
  let F := fun i x => min (G i x) (H x)
  have iu (i) : Integrable (fun x => ‖u i x‖^2) μ :=
    (hu i).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have ib : Integrable (fun x => ‖f x‖^2) μ :=
    hf.integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have idiff (i) : Integrable (fun x => ‖u i x - f x‖^2) μ :=
    ((hu i).sub hf).integrable_norm_pow (by decide : (2:ℕ) ≠ 0)
  have ig (i) : Integrable (G i) μ :=
    (((iu i).const_mul 2).add (ib.const_mul 2)).sub (idiff i)
  have ih : Integrable H μ := ib.const_mul 4
  have ic (i) : Integrable (F i) μ := (ig i).inf ih
  have nonneg (i x) : 0 ≤ G i x := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (u i x) (f x)) 2
    unfold G
    linarith only [h,sq_nonneg (‖u i x‖ - ‖f x‖)]
  have limit : Tendsto (fun i => ∫ x, F i x ∂μ) atTop (𝓝 (∫ x, H x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence H
      (fun i => (ic i).aestronglyMeasurable) ih ?_ ?_
    · intro i
      refine Eventually.of_forall fun x => ?_
      have h : 0 ≤ F i x := le_min (nonneg i x) (mul_nonneg (by norm_num) (sq_nonneg _))
      rw [Real.norm_of_nonneg h]
      exact min_le_right _ _
    · filter_upwards [point] with x hx
      have hy := (((hx.norm.pow 2).const_mul 2).add
        (tendsto_const_nhds (x := 2 * ‖f x‖^2))).sub
          ((hx.sub (tendsto_const_nhds (x := f x))).norm.pow 2)
      have eq : 2 * ‖f x‖^2 + 2 * ‖f x‖^2 - ‖f x-f x‖^2 = H x := by
        rw [sub_self,norm_zero]
        unfold H
        linarith
      rw [eq] at hy
      have clip := hy.min (tendsto_const_nhds (x := H x))
      rw [min_self] at clip
      exact clip
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have lower := limit.eventually_const_lt (sub_lt_self _ (half_pos hε))
  filter_upwards [upper (ε/4) (by positivity),lower] with i high low
  have estimate := low.trans_le (integral_mono (ic i) (ig i) (fun _ => min_le_left _ _))
  have parts : Integrable (fun x => 2 * ‖u i x‖^2 + 2 * ‖f x‖^2) μ :=
    ((iu i).const_mul 2).add (ib.const_mul 2)
  unfold H G at estimate
  rw [integral_const_mul,integral_sub parts (idiff i),
    integral_add ((iu i).const_mul 2) (ib.const_mul 2),integral_const_mul,integral_const_mul]
    at estimate
  have pos : 0 ≤ ∫ x, ‖u i x - f x‖^2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq,sub_zero,abs_of_nonneg pos]
  linarith only [estimate,high]

end Cusp.Cartesian
