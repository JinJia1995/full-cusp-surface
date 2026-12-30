import MHDFourCusp.TiltedChartCubic
import FullCuspModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Centered clocks on the physical transverse torus

The profile is independent of the small parameter. A single representative of
an angle difference works simultaneously for every clock, including slopes
on the boundary of the ball.
-/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open Cusp.FullCover (Angles Slope qCos vSin rate)
open PressureRows (Axis db dy)
open Divergence (dt)
open scoped ContDiff

private def phase (y₀ : Angles) (x : Point) : Angles :=
  fun j => x (some j.succ) - y₀ j

/-- Normalized tilt before multiplication by the amplitude ε. -/
def torusProfile (y₀ : Angles) (b : ℝ) (w : Slope) (x : Point) : ℝ :=
  rate (qCos b) vSin w (phase y₀ x) - 1

theorem torusProfile_rate (y₀ : Angles) (b : ℝ) (w : Slope) (ε s : ℝ)
    (z : Strip.Point 2) :
    1 + ε * torusProfile y₀ b w (atLabel s z) =
      rate (qCos (ε*b)) vSin (ε • w) (fun j => z j.succ - y₀ j) := by
  have h : phase y₀ (atLabel s z) = fun j => z j.succ - y₀ j := by
    funext j
    simp [phase,atLabel,dt,Cartesian.e]
  rw [torusProfile,h,rate,rate,real_inner_smul_left]
  unfold qCos
  ring

theorem torusProfile_smooth (y₀ : Angles) (b : ℝ) (w : Slope) :
    ContDiff ℝ ∞ (torusProfile y₀ b w) := by
  have h (j : Axis) : ContDiff ℝ ∞ (fun x : Point => phase y₀ x j) :=
    (contDiff_apply ℝ ℝ (some j.succ)).sub contDiff_const
  unfold torusProfile rate qCos
  simp only [FullCover.dot,FullCover.vSin_apply]
  exact ((contDiff_const.add (contDiff_const.mul
    ((contDiff_const.sub (h 0).cos).add (contDiff_const.sub (h 1).cos)))).add
    ((contDiff_const.mul (h 0).sin).add (contDiff_const.mul (h 1).sin))).sub contDiff_const

theorem torusProfile_time (y₀ : Angles) (b : ℝ) (w : Slope) (x : Point) (s : ℝ) :
    torusProfile y₀ b w (x + s • dt) = torusProfile y₀ b w x := by
  have h : phase y₀ (x + s • dt) = phase y₀ x := by
    funext j
    simp [phase,dt,Cartesian.e]
  rw [torusProfile,torusProfile,h]

theorem torusProfile_normal (y₀ : Angles) (b : ℝ) (w : Slope) (x : Point) (s : ℝ) :
    torusProfile y₀ b w (x + s • db) = torusProfile y₀ b w x := by
  have h : phase y₀ (x + s • db) = phase y₀ x := by
    funext j
    simp [phase,db,Divergence.dx,Cartesian.e,Pi.single_apply]
  rw [torusProfile,torusProfile,h]

private theorem rate_congr {z y : Angles}
    (h : ∀ j, (Real.sin (z j), Real.cos (z j)) = (Real.sin (y j), Real.cos (y j)))
    (κ : ℝ) (p : Slope) : rate (qCos κ) vSin p z = rate (qCos κ) vSin p y := by
  simp only [Prod.mk.injEq] at h
  simp only [rate,qCos,FullCover.dot,FullCover.vSin_apply,
    (h 0).1,(h 1).1,(h 0).2,(h 1).2]

private theorem turn (a c : ℝ) :
    (Real.sin (a + 2*Real.pi - c), Real.cos (a + 2*Real.pi - c)) =
      (Real.sin (a-c), Real.cos (a-c)) := by
  rw [add_sub_right_comm,Real.sin_add_two_pi,Real.cos_add_two_pi]

theorem torusProfile_periodic (y₀ : Angles) (b : ℝ) (w : Slope) (j : Axis) :
    Function.Periodic (torusProfile y₀ b w) ((2*Real.pi) • dy j) := by
  intro x
  apply congrArg (fun t : ℝ => t - 1)
  apply rate_congr
  intro k
  by_cases h : k = j
  · subst k
    simpa [phase,dy,Divergence.dx,Cartesian.e] using turn (x (some j.succ)) (y₀ j)
  · simp [phase,dy,Divergence.dx,Cartesian.e,Pi.single_apply,h]

/-- Choose both fundamental-domain coordinates once, not anew for each slope. -/
theorem torus_representative (y₀ z : Angles) :
    ∃ y : Angles, (∀ j, y j ∈ Ico 0 (2*Real.pi)) ∧
      ∀ κ p, rate (qCos κ) vSin p (fun j => y j - y₀ j) = rate (qCos κ) vSin p z := by
  have per (j : Axis) : Function.Periodic
      (fun t : ℝ => (Real.sin (t-y₀ j),Real.cos (t-y₀ j))) (2*Real.pi) :=
    fun t => turn t (y₀ j)
  have hp : 0 < 2*Real.pi := by positivity
  choose y hy heq using fun j => (per j).exists_mem_Ico₀ hp (z j + y₀ j)
  refine ⟨y,hy,rate_congr ?_⟩
  intro j
  simpa only [add_sub_cancel_right] using (heq j).symm

/-- Keep any permitted longitudinal coordinate and lift the transverse
difference to a label in the closed cell. -/
theorem torus_label {A B : Strip.Point 2} {a : ℝ}
    (lo : ∀ j : Fin 2, A j.succ = 0) (hi : ∀ j : Fin 2, B j.succ = 2*Real.pi)
    (ha : a ∈ Icc (A 0) (B 0)) (y₀ z : Angles) :
    ∃ x : Icc A B, x.val 0 = a ∧ ∀ κ p,
      rate (qCos κ) vSin p (fun j => x.val j.succ - y₀ j) = rate (qCos κ) vSin p z := by
  obtain ⟨y,hy,heq⟩ := torus_representative y₀ z
  let u : Strip.Point 2 := Fin.cases a y
  have h : u ∈ Icc A B := by
    constructor
    · intro k
      cases k using Fin.cases with
      | zero => exact ha.1
      | succ j => simpa [u,lo j] using (hy j).1
    · intro k
      cases k using Fin.cases with
      | zero => exact ha.2
      | succ j => simpa [u,hi j] using (hy j).2.le
  refine ⟨⟨u,h⟩,rfl,?_⟩
  simpa [u] using heq

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
