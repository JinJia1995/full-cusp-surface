import MHDFourCusp.TiltedChartTorus
import FullCuspSine

/-!
# Lifting pressure spacing to the physical sine chart

The angular representative can cross a period seam. On the positive
cosine branch, changing to principal angles is a translation by whole
periods and preserves the normal derivative of the graph.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp
open FullCover (Angles)
open PressureRows (Axis Chart D dy)

def liftedSpacing (q : Chart) (t₀ : ℝ) (v : FullSine.X) : ℝ :=
  q.J (atLabel (t₀+v.1) (Fin.cases v.2.2 v.2.1))

theorem spacing_periodic (q : Chart) {v : Point} (per : Function.Periodic q.Φ v) :
    Function.Periodic q.J v := by
  intro x
  unfold Chart.J D
  rw [← fderiv_comp_add_right v,funext per]

private theorem principal_turn {x : ℝ} (hc : 0 < Real.cos x) :
    ∃ n : ℤ, (n:ℝ)*(2*Real.pi) = x - Real.arcsin (Real.sin x) := by
  apply (Real.cos_eq_one_iff _).mp
  have h : Real.sqrt (1-Real.sin x^2) = Real.cos x := by
    rw [show 1-Real.sin x^2 = Real.cos x^2 by linarith only [Real.sin_sq_add_cos_sq x]]
    exact Real.sqrt_sq hc.le
  rw [Real.cos_sub,Real.cos_arcsin,h,Real.sin_arcsin (Real.neg_one_le_sin x) (Real.sin_le_one x)]
  linarith only [Real.sin_sq_add_cos_sq x]

/-- The lift leaves the time and longitudinal label unchanged. In
particular this identity does not require a periodic clock map. -/
theorem liftedSpacing_eq (q : Chart) (t₀ : ℝ)
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (z : Angles) (y : Strip.Point 2)
    (hc : ∀ j : Fin 2, 0 < Real.cos (y j.succ-z j)) (s : ℝ) :
    liftedSpacing q t₀ (s, (fun j : Fin 2 => z j + Real.arcsin (Real.sin (y j.succ-z j))), y 0) =
      q.J (atLabel (t₀+s) y) := by
  choose n hn using fun j => principal_turn (hc j)
  let v (j : Axis) := n j • ((2*Real.pi) • (Pi.single j.succ 1 : Strip.Point 2))
  let y' : Strip.Point 2 :=
    Fin.cases (y 0) (fun j : Fin 2 => z j + Real.arcsin (Real.sin (y j.succ-z j)))
  have labels : y' = y - v 0 - v 1 := by
    funext k
    cases k using Fin.cases with
    | zero => simp [y',v,Pi.single_apply]
    | succ j =>
      have hv : v 0 j.succ + v 1 j.succ = (n j : ℝ)*(2*Real.pi) := by
        simp only [v,Pi.smul_apply,Pi.single_apply,Fin.succ_inj]
        revert j
        rw [Fin.forall_fin_two]
        constructor <;> norm_num
      simp only [y',Fin.cases_succ,Pi.sub_apply,sub_sub,hv,hn j]
      ring
  have shift (j : Axis) : Cartesian.spatial 2 (v j) = n j • ((2*Real.pi) • dy j) := by
    unfold v
    rw [map_zsmul,map_smul,Cartesian.spatial_single]
    rfl
  change q.J (atLabel (t₀+s) y') = _
  rw [labels,atLabel,map_sub,map_sub,shift,shift,← add_sub_assoc,← add_sub_assoc,
    ((spacing_periodic q (per 1)).zsmul (n 1)).sub_eq,
    ((spacing_periodic q (per 0)).zsmul (n 0)).sub_eq]
  rfl

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
