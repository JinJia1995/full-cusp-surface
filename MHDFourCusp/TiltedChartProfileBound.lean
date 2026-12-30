import MHDFourCusp.TiltedChartTorus
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A common profile budget for all normalized torus clocks

A directional derivative of a single Fourier mode rotates its two
coefficients and multiplies them by one coordinate of the direction.
The sum of their absolute values therefore controls *every* derivative
in operator norm. Neither the centre, the evaluation point nor the
length of the word enters the budget.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp
open FullCover (Angles Slope)
open scoped ContDiff

private def wave (j : Fin 2) (z c u v : ℝ) (x : Point) : ℝ :=
  c + u * Real.cos (x (some j.succ)-z) + v * Real.sin (x (some j.succ)-z)

private theorem wave_smooth (j : Fin 2) (z c u v : ℝ) :
    ContDiff ℝ ∞ (wave j z c u v) := by
  have p : ContDiff ℝ ∞ (fun x : Point => x (some j.succ)-z) :=
    (contDiff_apply ℝ ℝ (some j.succ)).sub contDiff_const
  exact (contDiff_const.add (contDiff_const.mul p.cos)).add (contDiff_const.mul p.sin)

private theorem wave_along (j : Fin 2) (z c u v : ℝ) (d : Point) :
    (ContinuousLinearMap.apply ℝ ℝ d) ∘ fderiv ℝ (wave j z c u v) =
      wave j z 0 (v*d (some j.succ)) (-u*d (some j.succ)) := by
  funext x
  have hp := (hasFDerivAt_apply (𝕜 := ℝ) (some j.succ) x).sub_const z
  have h := ((hp.cos.const_mul u).const_add c).add (hp.sin.const_mul v)
  change fderiv ℝ (wave j z c u v) x d = _
  unfold wave
  rw [h.fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  ring

private theorem wave_norm (j : Fin 2) (z c u v : ℝ) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (wave j z c u v) x‖ ≤ |c|+|u|+|v| := by
  induction n generalizing c u v with
  | zero =>
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,wave]
    refine (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    · rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  | succ n ih =>
    rw [← norm_iteratedFDeriv_fderiv]
    refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_
    intro m
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro d
    let e := ContinuousLinearMap.apply ℝ ℝ d
    have bound := ih 0 (v*d (some j.succ)) (-u*d (some j.succ))
    rw [← wave_along j z c u v d,
      e.iteratedFDeriv_comp_left (i := n)
        ((wave_smooth j z c u v).contDiffAt.fderiv_right (m := ∞) (by simp))
        (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞))))] at bound
    have price : |(0:ℝ)| + |v*d (some j.succ)| + |-u*d (some j.succ)| ≤
        (|c|+|u|+|v|)*‖d‖ := by
      rw [abs_zero,zero_add,abs_mul,abs_mul,abs_neg,← add_mul]
      exact mul_le_mul (by linarith only [abs_nonneg c])
        (norm_le_pi_norm d (some j.succ)) (abs_nonneg _) (by positivity)
    rw [mul_right_comm]
    exact (ContinuousMultilinearMap.le_opNorm _ m).trans
      (mul_le_mul_of_nonneg_right (bound.trans price) (by positivity))

variable (z : Angles) {b : ℝ} {w : Slope}

private theorem profile_split (b : ℝ) (w : Slope) :
    torusProfile z b w = fun x => wave 0 (z 0) (-b) b (w 0) x +
      wave 1 (z 1) (-b) b (w 1) x := by
  funext x
  simp only [torusProfile,FullCover.rate,FullCover.qCos,FullCover.dot,FullCover.vSin_apply]
  change 1 + -b * ((1-Real.cos (x (some (0 : Fin 2).succ)-z 0)) +
    (1-Real.cos (x (some (1 : Fin 2).succ)-z 1))) +
    (w 0 * Real.sin (x (some (0 : Fin 2).succ)-z 0) +
      w 1 * Real.sin (x (some (1 : Fin 2).succ)-z 1)) - 1 = _
  unfold wave
  ring

/-- A single bound, uniform even over the derivative order. -/
theorem torusProfile_iterated (hw : ‖w‖ ≤ b) (n : ℕ) (x : Point) :
    ‖iteratedFDeriv ℝ n (torusProfile z b w) x‖ ≤ 6*b := by
  have hb := (norm_nonneg _).trans hw
  have one (j : Fin 2) : ‖iteratedFDeriv ℝ n (wave j (z j) (-b) b (w j)) x‖ ≤ 3*b := by
    apply (wave_norm j (z j) (-b) b (w j) n x).trans
    rw [abs_neg,abs_of_nonneg hb]
    have hj : |w j| ≤ b := (PiLp.norm_apply_le w j).trans hw
    linarith only [hj]
  have smooth (j : Fin 2) : ContDiffAt ℝ n (wave j (z j) (-b) b (w j)) x :=
    (wave_smooth _ _ _ _ _).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr (le_top (a := (n : ℕ∞))))
  rw [profile_split,iteratedFDeriv_add_apply' (smooth 0) (smooth 1)]
  exact (norm_add_le _ _).trans ((add_le_add (one 0) (one 1)).trans_eq (by ring))

private theorem scalar_jet_norm {f : Point → ℝ} {x : Point}
    (hf : ContDiffAt ℝ ∞ f x) (β : Word) :
    ‖jet β f x‖ ≤ ‖iteratedFDeriv ℝ β.length f x‖ := by
  induction β generalizing f with
  | nil => rw [List.length_nil,norm_iteratedFDeriv_zero]; exact le_rfl
  | cons i β ih =>
    rw [jet_cons,List.length_cons]
    have h := norm_iteratedFDeriv_clm_apply_const (c := Cartesian.e i) (n := β.length)
      (hf.fderiv_right (m := ∞) (by simp))
      (WithTop.coe_le_coe.mpr (le_top (a := (β.length : ℕ∞))))
    have hi : ‖Cartesian.e i‖ = 1 :=
      (Pi.norm_single (G := fun _ : Index => ℝ) (i := i) 1).trans norm_one
    rw [norm_iteratedFDeriv_fderiv,hi,one_mul] at h
    exact (ih (step_smooth hf i)).trans h

/-- The same budget applies to all Cartesian words, including the empty word. -/
theorem torusProfile_jet (hw : ‖w‖ ≤ b) (β : Word) (x : Point) :
    ‖jet β (torusProfile z b w) x‖ ≤ 6*b :=
  (scalar_jet_norm (torusProfile_smooth z b w).contDiffAt β).trans
    (torusProfile_iterated z hw β.length x)

theorem torusProfile_bound (hw : ‖w‖ ≤ b) (x : Point) :
    |torusProfile z b w x| ≤ 6*b := torusProfile_jet z hw [] x

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torusProfile_iterated
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torusProfile_jet
