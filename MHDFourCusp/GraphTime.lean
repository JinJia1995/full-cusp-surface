import MHDFourCusp.PlaneEquations
import MHDFourCusp.ConeSpeed

/-!
# The physical system in graph time

Take t = F(s,x) and pull the field back with x fixed. We work with
the time coefficient before division by Fₛ. The same calculation
therefore applies to a local increase of the graph over a plateau.
-/

set_option autoImplicit false
namespace MHDFourCusp.MHD.GraphTime
open PlaneEquations ConeSpeed
noncomputable section

def chart (F : Scalar) (q : Point) : Point := (F q, q.2)
def ds (F : Scalar) (q : Point) := fderiv ℝ F q (1,0)
def dx (F : Scalar) (q : Point) := fderiv ℝ F q (0,1)

def time (d : ℝ) (u : State) : State →L[ℝ] State :=
  ContinuousLinearMap.id ℝ State - d • longitudinal u

theorem time_apply (d : ℝ) (u z : State) :
    time d u z = z - d • longitudinal u z := rfl

def equation (F : Scalar) (V : Field) (q : Point) : State :=
  time (dx F q) (V q) (fderiv ℝ V q (1,0)) +
  ds F q • longitudinal (V q) (fderiv ℝ V q (0,1))

variable {F : Scalar} {q : Point} {U : Field}

theorem chart_deriv (hf : DifferentiableAt ℝ F q) (v : Point) :
    fderiv ℝ (chart F) q v = (fderiv ℝ F q v, v.2) := by
  unfold chart
  rw [(hf.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv]
  rfl

theorem chain (hf : DifferentiableAt ℝ F q) (hu : DifferentiableAt ℝ U (chart F q)) :
    fderiv ℝ (U ∘ chart F) q (1,0) = ds F q • fderiv ℝ U (chart F q) (1,0) ∧
    fderiv ℝ (U ∘ chart F) q (0,1) =
    dx F q • fderiv ℝ U (chart F q) (1,0) + fderiv ℝ U (chart F q) (0,1) := by
  have hd : DifferentiableAt ℝ (chart F) q := hf.prodMk differentiableAt_snd
  rw [fderiv_comp q hu hd]
  simp only [ContinuousLinearMap.comp_apply, chart_deriv hf, ds, dx]
  constructor
  · rw [← map_smul]
    simp
  · rw [← map_smul, ← map_add]
    simp

/-- The residual is multiplied by Fₛ. This gives both directions of
the equivalence on every nonsingular part of the graph. -/
theorem residual (hf : DifferentiableAt ℝ F q) (hu : DifferentiableAt ℝ U (chart F q)) :
    equation F (U ∘ chart F) q = ds F q •
      (fderiv ℝ U (chart F q) (1,0) +
        longitudinal (U (chart F q)) (fderiv ℝ U (chart F q) (0,1))) := by
  obtain ⟨hs,hx⟩ := chain hf hu
  unfold equation
  rw [hs,hx,time_apply]
  simp only [Function.comp_apply, map_smul, map_add, smul_add]
  rw [smul_comm (dx F q) (ds F q)]
  abel

theorem equation_iff (hf : DifferentiableAt ℝ F q) (hu : DifferentiableAt ℝ U (chart F q))
    (hs : ds F q ≠ 0) :
    equation F (U ∘ chart F) q = 0 ↔ fderiv ℝ U (chart F q) (1,0) =
      -longitudinal (U (chart F q)) (fderiv ℝ U (chart F q) (0,1)) := by
  rw [residual hf hu, smul_eq_zero, or_iff_right hs, add_eq_zero_iff_eq_neg]

theorem from_solution {b : ℝ} (hf : DifferentiableAt ℝ F q)
    (h : SolutionAt b U (chart F q)) : equation F (U ∘ chart F) q = 0 := by
  rw [residual hf (h.smooth.differentiableAt (by decide)), h.ambient.self_of_nhds,
    neg_add_cancel, smul_zero]

theorem time_symmetric {u : State} (hu : u ∈ Ω) (d : ℝ) (z w : State) :
    metric u (time d u z) w = metric u z (time d u w) := by
  simp only [time_apply, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, longitudinal, symbol_adj 0 hu z w]

theorem time_lower {u : State} (hu : u ∈ Ω)
    (hv : |u (v 0)| + speed u ≤ 7/4) {d : ℝ} (hd : |d| ≤ 1/2) (z : State) :
    1/8 * metric u z z ≤ metric u (time d u z) z := by
  have h := (symbol_bound 0 hu z).trans
    (mul_le_mul_of_nonneg_right hv (metric_nonneg hu z))
  have hm := mul_le_mul hd h (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at hm
  simp only [time_apply, map_sub, map_smul, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, longitudinal]
  linarith only [(le_abs_self _).trans hm]

theorem uniform_time :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall rest r ⊆ oblique ∧
    ∀ u ∈ Metric.closedBall rest r, ∀ d : ℝ, |d| ≤ 1/2 → ∀ z : State,
      1/8 * metric u z z ≤ metric u (time d u z) z := by
  obtain ⟨r,hr,hb,h⟩ := closed_ball_speed speed_margin
  exact ⟨r, hr,hb, fun u hu _ hd => time_lower (hb hu).1 (h u hu 0).le hd⟩

/-- Affine interpolation between two spacelike graphs. -/
def interpolate (L R : ℝ → ℝ) (q : Point) := L q.2 + q.1 * (R q.2 - L q.2)

theorem interpolation {L R : ℝ → ℝ} (hl : DifferentiableAt ℝ L q.2)
    (hr : DifferentiableAt ℝ R q.2) :
    DifferentiableAt ℝ (interpolate L R) q ∧
    ds (interpolate L R) q = R q.2 - L q.2 ∧
    dx (interpolate L R) q = (1-q.1)*deriv L q.2 + q.1*deriv R q.2 := by
  have hl' := hl.hasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) q hasFDerivAt_snd
  have hr' := hr.hasDerivAt.comp_hasFDerivAt (𝕜 := ℝ) q hasFDerivAt_snd
  have hf := hl'.add (hasFDerivAt_fst.mul (hr'.sub hl'))
  simp only [Function.comp_apply] at hf
  refine ⟨hf.differentiableAt, ?_, ?_⟩
  · unfold ds interpolate
    rw [hf.fderiv]
    simp
  · unfold dx interpolate
    rw [hf.fderiv]
    simp
    ring

theorem interpolation_slope {L R : ℝ → ℝ} (hl : DifferentiableAt ℝ L q.2)
    (hr : DifferentiableAt ℝ R q.2) (hs : q.1 ∈ Set.Icc (0:ℝ) 1)
    (hl' : |deriv L q.2| ≤ 1/2) (hr' : |deriv R q.2| ≤ 1/2) :
    |dx (interpolate L R) q| ≤ 1/2 := by
  rw [(interpolation hl hr).2.2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hs.2), abs_of_nonneg hs.1]
  linarith only [mul_le_mul_of_nonneg_left hl' (sub_nonneg.mpr hs.2),
    mul_le_mul_of_nonneg_left hr' hs.1]

end
end MHDFourCusp.MHD.GraphTime
