import MHDFourCusp.TiltedLowerClockScale
import MHDFourCusp.TiltedChartProfileBound

/-!
# A compact parametrization of the entire tilted clock family

Take sin and cos of each center coordinate separately. No choice of a
representative of the angles and no shrinking of the slope disk occurs.
All profiles, including the flat member, fit in one fixed parameter set.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open FullCover (Angles Slope)
open PressureRows (Axis dy db)
open Divergence (dt)
open scoped ContDiff

private def waveSample (j : Fin 2) (b s c : Fin 7) (p : ClockParameter × Point) : ℝ :=
  let a := p.2 (some j.succ)
  (-(p.1 0)) * (1-(Real.cos a * p.1 c + Real.sin a * p.1 s)) +
    p.1 b * (Real.sin a * p.1 c - Real.cos a * p.1 s)

private theorem waveSample_smooth (j : Fin 2) (b s c : Fin 7) :
    ContDiff ℝ ∞ (waveSample j b s c) := by
  have h (i : Fin 7) : ContDiff ℝ ∞ (fun p : ClockParameter × Point => p.1 i) :=
    (contDiff_apply ℝ ℝ i).comp contDiff_fst
  have ha : ContDiff ℝ ∞ (fun p : ClockParameter × Point => p.2 (some j.succ)) :=
    (contDiff_apply ℝ ℝ _).comp contDiff_snd
  exact ((h 0).neg.mul (contDiff_const.sub
    ((ha.cos.mul (h c)).add (ha.sin.mul (h s))))).add
      ((h b).mul ((ha.sin.mul (h c)).sub (ha.cos.mul (h s))))

def torusPencil (D : ℝ) : ClockProfiles :=
  ⟨Metric.closedBall 0 (max 1 D),isCompact_closedBall _ _,
    ⟨0,Metric.mem_closedBall_self (zero_le_one.trans (le_max_left _ _))⟩,
    fun p => waveSample 0 1 3 4 p + waveSample 1 2 5 6 p,
    (waveSample_smooth _ _ _ _).add (waveSample_smooth _ _ _ _)⟩

theorem torusPencil_mem (z : Angles) {D d : ℝ} {w : Slope} (hd : d ≤ D) (hw : ‖w‖ ≤ d) :
    (torusPencil D).Mem (torusProfile z d w) := by
  let p : ClockParameter := ![d,w 0,w 1,Real.sin (z 0),Real.cos (z 0),Real.sin (z 1),Real.cos (z 1)]
  have h₀ : 0 ≤ d := (norm_nonneg _).trans hw
  have h : d ≤ max 1 D := hd.trans (le_max_right _ _)
  have hh : (1:ℝ) ≤ max 1 D := le_max_left _ _
  refine ⟨p,?_,?_⟩
  · change p ∈ Metric.closedBall 0 (max 1 D)
    rw [Metric.mem_closedBall, dist_zero_right,pi_norm_le_iff_of_nonneg (h₀.trans h)]
    intro i
    rw [Real.norm_eq_abs]
    fin_cases i
    · exact (abs_of_nonneg h₀).trans_le h
    · exact (PiLp.norm_apply_le w 0).trans (hw.trans h)
    · exact (PiLp.norm_apply_le w 1).trans (hw.trans h)
    · exact (Real.abs_sin_le_one _).trans hh
    · exact (Real.abs_cos_le_one _).trans hh
    · exact (Real.abs_sin_le_one _).trans hh
    · exact (Real.abs_cos_le_one _).trans hh
  · funext x
    simp only [torusProfile,FullCover.rate,FullCover.qCos,FullCover.dot,FullCover.vSin_apply]
    change 1 + -d * ((1-Real.cos (x (some (0 : Fin 2).succ)-z 0)) +
      (1-Real.cos (x (some (1 : Fin 2).succ)-z 1))) +
      (w 0 * Real.sin (x (some (0 : Fin 2).succ)-z 0) +
        w 1 * Real.sin (x (some (1 : Fin 2).succ)-z 1)) - 1 =
        waveSample 0 1 3 4 (p,x) + waveSample 1 2 5 6 (p,x)
    simp [waveSample,p,Real.cos_sub,Real.sin_sub]
    ring

theorem torusPencil_flat (D : ℝ) : (torusPencil D).Mem 0 := by
  refine ⟨0,Metric.mem_closedBall_self (zero_le_one.trans (le_max_left _ _)),?_⟩
  funext x
  change 0 = waveSample 0 1 3 4 (0,x) + waveSample 1 2 5 6 (0,x)
  simp [waveSample]

/-- The full compact box also consists of time- and label-independent
periodic profiles. This permits choosing every price before the center
and the normalized slope are specified. -/
theorem torusPencil_invariant (D : ℝ) {ψ : Point → ℝ} (h : (torusPencil D).Mem ψ) :
    (∀ x (s : ℝ), ψ (x + s • dt) = ψ x) ∧
    (∀ x (s : ℝ), ψ (x + s • db) = ψ x) ∧
    ∀ i : Axis, Function.Periodic ψ ((2*Real.pi) • dy i) := by
  obtain ⟨a,_,rfl⟩ := h
  change (∀ x (s : ℝ), waveSample 0 1 3 4 (a,x+s • dt) + waveSample 1 2 5 6 (a,x+s • dt)
    = waveSample 0 1 3 4 (a,x) + waveSample 1 2 5 6 (a,x)) ∧ _
  refine ⟨by intro x s; simp [waveSample,dt,Cartesian.e],?_,?_⟩
  · intro x s
    simp [ClockProfiles.eval,torusPencil,waveSample,db,Divergence.dx,Cartesian.e,Pi.single_apply]
  · intro i x
    fin_cases i <;>
      simp [ClockProfiles.eval,torusPencil,waveSample,dy,Divergence.dx,Cartesian.e,Pi.single_apply,
        Real.sin_add_two_pi,Real.cos_add_two_pi]

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torusPencil_mem
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torusPencil_flat
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.torusPencil_invariant
