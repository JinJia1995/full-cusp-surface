import MHDFourCusp.TiltedChartAngularTaylor
import MHDFourCusp.TiltedChartFlatEntry
import MHDFourCusp.TiltedChartLift
import MHDFourCusp.TiltedChartTrial

/-!
# Entrance oscillation from the first angular letters

Work directly in the closed period cell. The physical lift has the
same angular derivatives as the pressure spacing there. A single
chord in the cell therefore costs at most two periods, also on a face.
No bound on a derivative of the trial clock or periodicity is needed.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X ey)
open FullBoundary (Problem Development)
open PressureRows (Chart D db dy)

/-- The angular derivative of the unwrapped lift at the entrance.
This is an identity of derivatives in the ambient spaces. -/
theorem liftedSpacing_angle {q : Chart} {s : ℝ} {y : Strip.Point 2}
    (hd : DifferentiableAt ℝ q.J (atLabel s y)) (j : Fin 2) :
    History.along (ey j) (liftedSpacing q s) (0,(fun k => y k.succ),y 0) =
      D (dy j) q.J (atLabel s y) := by
  let x : X := (0,(fun k => y k.succ),y 0)
  let labels : X → Strip.Point 2 := fun v => Fin.cases v.2.2 v.2.1
  let back := fun v : X => atLabel (s+v.1) (labels v)
  have tags : labels x = y := by
    funext k
    cases k using Fin.cases <;> rfl
  have base : back x = atLabel s y := by
    unfold back
    rw [tags]
    simp [x]
  have lab : ContDiff ℝ 1 labels := by
    apply contDiff_pi.mpr
    intro k
    cases k using Fin.cases with
    | zero => exact contDiff_snd.snd
    | succ k =>
      simp only [labels,Fin.cases_succ]
      fun_prop
  have comp : ContDiff ℝ 1 back :=
    ((contDiff_const.add contDiff_fst).smul contDiff_const).add
      ((Cartesian.spatial 2).contDiff.comp lab)
  have diff : DifferentiableAt ℝ (liftedSpacing q s) x :=
    (show DifferentiableAt ℝ q.J (back x) by rwa [base]).comp x
      (comp.differentiable le_rfl x)
  have line : (liftedSpacing q s ∘ fun r : ℝ => x + r • ey j) =
      (q.J ∘ fun r : ℝ => atLabel s y + r • dy j) := by
    funext r
    have tag : labels (x + r • ey j) =
        y + r • (Pi.single j.succ 1 : Strip.Point 2) := by
      funext k
      cases k using Fin.cases <;> simp [labels,x,FullSine.ey,Pi.single_apply]
    have time : s+(x + r • ey j).1 = s := by simp [x,FullSine.ey]
    change q.J (atLabel (s+(x + r • ey j).1) (labels (x + r • ey j))) = _
    rw [time,tag,atLabel,map_add,map_smul,Cartesian.spatial_single,← add_assoc]
    rfl
  have dx : HasDerivAt (fun r : ℝ => x + r • ey j) (ey j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (ey j)).const_add x
  have dy' : HasDerivAt (fun r : ℝ => atLabel s y + r • dy j) (dy j) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (dy j)).const_add (atLabel s y)
  have lhs := diff.hasFDerivAt.comp_hasDerivAt_of_eq 0 dx (by simp)
  rw [line] at lhs
  exact lhs.unique (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 dy' (by simp))

variable {P : Problem 2 State} {u : Development P} {q₀ : Chart} {i : Family}
  {a b : Strip.Point 2} {t₀ ε K E : ℝ} {w : Budget}

/-- Exact cost on one closed cell, for any choice of trial clock. -/
theorem Trial.entry_osc {g : Icc a b → ℝ} (d : Trial u q₀ t₀ i ε g w)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (entry : ∀ θ : Angles, θ ∈ Icc 0 (fun _ => 2*Real.pi) →
      ∀ l ∈ Icc (a 0) (b 0), History.AngularEntry (liftedSpacing d.q t₀) (0,θ,l) K E)
    (y z : Icc a b) (same : y.val 0 = z.val 0) :
    |d.q.J (d.F (atLabel 0 y)) - d.q.J (d.F (atLabel 0 z))| ≤ 4*Real.pi*E := by
  have diff (x : Icc a b) : DifferentiableAt ℝ d.q.J (atLabel t₀ x) := by
    have h := (d.data 0 ⟨le_rfl,d.pos⟩ x).1
    simp only [d.clock,zero_mul,add_zero] at h
    exact (h.valid.J_D db).diff
  have hd (x : Strip.Point 2) (hx : x ∈ Icc a b) :
      DifferentiableAt ℝ d.q.J (atLabel t₀ x) := diff ⟨x,hx⟩
  simp only [d.clock,zero_mul,add_zero]
  refine transverse_oscillation (fun j => by rw [lo,up,sub_zero]) hd ?_ y z same
  intro x hx j
  have side : (fun k : Fin 2 => x k.succ) ∈ Icc (0 : Angles) (fun _ => 2*Real.pi) := by
    constructor <;> intro k
    · change 0 ≤ x k.succ
      rw [← lo k]
      exact hx.1 _
    · change x k.succ ≤ 2*Real.pi
      rw [← up k]
      exact hx.2 _
  rw [← liftedSpacing_angle (hd x hx)]
  exact (entry _ side _ ⟨hx.1 0,hx.2 0⟩).angle j

/-- The amplitude threshold is fixed before the cell, the chart and
the entrance time. The order-53 entrance bound pays the order-52 test. -/
theorem Budget.entry_osc (w : Budget) (hJ : 0 < w.J₀) (D₀ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {P : Problem 2 State} {u : Development P} {q₀ : Chart}
      {a b : Strip.Point 2} {t₀ : ℝ} {i : Family} {K : ℝ}
      (d : Trial u q₀ t₀ i ε (fun _ : Icc a b => 1) w),
      (∀ j : Fin 2, a j.succ = 0) → (∀ j : Fin 2, b j.succ = 2*Real.pi) →
      (∀ θ : Angles, ∀ l ∈ Icc (a 0) (b 0),
        History.AngularEntry (liftedSpacing d.q t₀) (0,θ,l) K (D₀*ε^53)) →
      ∀ y z : Icc a b, y.val 0 = z.val 0 →
        |d.q.J (d.F (atLabel 0 y)) - d.q.J (d.F (atLabel 0 z))| ≤ w.J₀*ε^52 := by
  have fee : ∀ᶠ x : ℝ in 𝓝 0, 4*Real.pi*D₀*x < w.J₀ :=
    (show ContinuousAt (fun x : ℝ => 4*Real.pi*D₀*x) 0 by fun_prop).eventually_lt
      continuousAt_const (by simpa using hJ)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε h
  intro P u q₀ a b t₀ i K d lo up entry y z same
  apply (d.entry_osc lo up (fun θ _ => entry θ) y z same).trans
  rw [show 4*Real.pi*(D₀*ε^53) = (4*Real.pi*D₀*ε)*ε^52 by ring]
  exact mul_le_mul_of_nonneg_right h.le (by positivity)

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Budget.entry_osc
