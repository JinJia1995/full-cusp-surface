import MHDFourCusp.TiltedChartLift
import MHDFourCusp.TiltedChartSheet
import MHDFourCusp.TiltedChartWell

/-!
# Smoothness of the physical lift on every open sheet

The principal angular lift can leave the period cell. Translate the
angular centre and the representative by the same amount. This rewrites
the lifted spacing as the original spacing composed with an affine map
even across a period seam. No derivative of a choice of representatives
or of the sheet clock is required.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set
open FullBoundary (Problem Development)
open FullCover (Angles Slope)
open FullLeaves
open PressureRows (Axis Chart dy)
open scoped ContDiff

/-- A smooth point of the original graph gives a smooth point at its
principal representative, even when the original label is on a face. -/
theorem liftedSpacing_smooth {q : Chart} {t₀ t : ℝ} {z : Angles} {y : Cusp.Strip.Point 2}
    (per : ∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j))
    (hc : ∀ j : Fin 2, 0 < Real.cos (y j.succ-z j))
    (smooth : Smooth q (atLabel (t₀+t) y)) :
    ContDiffAt ℝ ∞ (liftedSpacing q t₀)
      (t,(fun j : Fin 2 => z j + Real.arcsin (Real.sin (y j.succ-z j))),y 0) := by
  let θ : Angles := fun j => z j + Real.arcsin (Real.sin (y j.succ-z j))
  let labels : FullSine.X → Cusp.Strip.Point 2 :=
    fun v => Fin.cases v.2.2 (fun j => v.2.1 j - θ j + y j.succ)
  let back := fun v : FullSine.X => atLabel (t₀+v.1) (labels v)
  have eq : liftedSpacing q t₀ = q.J ∘ back := by
    funext v
    let center : Angles := fun j => v.2.1 j - θ j + z j
    have diff (j : Fin 2) : labels v j.succ - center j = y j.succ-z j := by
      simp only [labels,Fin.cases_succ,center,add_sub_add_left_eq_sub]
    have angles : (fun j : Fin 2 =>
        center j + Real.arcsin (Real.sin (labels v j.succ-center j))) = v.2.1 := by
      funext j
      rw [diff j]
      exact (add_assoc _ _ _).trans (sub_add_cancel _ (θ j))
    have shift := liftedSpacing_eq q t₀ per center (labels v)
      (fun j => by rw [diff j]; exact hc j) v.1
    rw [angles] at shift
    exact shift
  have lab : ContDiff ℝ ∞ labels := by
    apply contDiff_pi.mpr
    intro j
    cases j using Fin.cases with
    | zero => exact contDiff_snd.snd
    | succ j =>
      simp only [labels,Fin.cases_succ]
      fun_prop
  have comp : ContDiff ℝ ∞ back :=
    ((contDiff_const.add contDiff_fst).smul contDiff_const).add
      ((Cartesian.spatial 2).contDiff.comp lab)
  have base : labels (t,θ,y 0) = y := by
    funext j
    cases j using Fin.cases with
    | zero => rfl
    | succ j => simp [labels]
  have reg : ContDiffAt ℝ ∞ q.J (back (t,θ,y 0)) := by
    rw [show back (t,θ,y 0) = atLabel (t₀+t) y by simp only [back,base]]
    exact step_smooth smooth.graph normalIndex
  rw [eq]
  exact reg.comp _ comp.contDiffAt

variable {a b : Cusp.Strip.Point 2} {P : Problem 2 State} {u : Development P}
    {q₀ : Chart} {t₀ ε κ : ℝ} {i : Family} {p : Slope} {z : Angles}

theorem Sheet.lift_smooth_all
    (h : Sheet u q₀ t₀ i ε (fun y : Icc a b => History.speed κ p (offset z y)))
    (per : ∀ j : Axis, Function.Periodic h.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    {s : ℝ} (hs : s ∈ Ico 0 h.T) {x : Well.Z} (hx : Well.inWell x)
    {l : ℝ} (hl : l ∈ Icc (a 0) (b 0)) :
    ContDiffAt ℝ ∞ (liftedSpacing h.q t₀) (Well.H κ s p x,History.liftAngle z x,l) := by
  obtain ⟨y,hy,eq,hc⟩ := History.angle_label lo up z hx hl
  have rep : History.liftAngle z x =
      fun j : Fin 2 => z j + Real.arcsin (Real.sin (y.val j.succ-z j)) := by
    rw [← eq]
    funext j
    have c : FullSine.coord (Well.coords (History.angleFrom z y)) j =
        Real.sin (History.angleFrom z y j) := by
      revert j
      rw [Fin.forall_fin_two]
      simp [FullSine.coord,Well.coords]
    rw [History.liftAngle,c]
    rfl
  rw [rep,← hy,← eq,History.well_time hc]
  exact liftedSpacing_smooth (y := y.val) (z := z) per hc (h.ray y s hs).1

theorem Sheet.lift_smooth
    (h : Sheet u q₀ t₀ i ε (fun y : Icc a b => History.speed κ p (offset z y)))
    (per : ∀ j : Axis, Function.Periodic h.q.Φ ((2*Real.pi) • dy j))
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    {s : ℝ} (hs : s ∈ Ico 0 h.T) {x : Well.Z} (hx : Well.inWell x)
    {l : ℝ} (hl : l ∈ Icc (a 0) (b 0)) :
    ContDiffAt ℝ 2 (liftedSpacing h.q t₀) (Well.H κ s p x,History.liftAngle z x,l) :=
  (h.lift_smooth_all per lo up hs hx hl).of_le (by decide)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Sheet.lift_smooth
