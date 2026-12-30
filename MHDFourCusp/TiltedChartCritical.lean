import MHDFourCusp.TiltedChartAssembly
import MHDFourCusp.TiltedChartLiftBend
import MHDFourCusp.TiltedChartEdge

/-!
# Reducing the angular test to critical labels on regular slices

The low longitudinal section is shared by all clocks. Only the original
pressure map has to be periodic. Its derivative, the representative
change, the two edge signs and the lower curvature on the sine chart are
accounted for here.
-/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open PressureRows (Chart Axis dy)
open FullCover (Angles Slope)
open FullLeaves
open History (speed angleFrom liftAngle)
open scoped ContDiff

/-- No conditions on the position or even the existence of critical
labels. Only the mixed and transverse estimates are tested there. -/
def CriticalData (w : Prices) (q : Chart) (t₀ T ε κ r : ℝ) (z : Angles) (p : Slope) : Prop :=
  (∀ j : Axis, Function.Periodic q.Φ ((2*Real.pi) • dy j)) ∧
  ∀ᶠ s in 𝓝[<] T, ∀ x, Well.inWell x → ∀ v ∈ Ioo (-r) r,
    let y := (Well.H κ s p x,liftAngle z x,v)
    fderiv ℝ (liftedSpacing q t₀) y FullSine.ea = 0 →
      History.AngularBlocks (liftedSpacing q t₀) y w.K (w.D*ε^52)

theorem Sheet.angular_data {w : Prices} {i : Family} {P : Problem 2 State} {u : Development P}
    {a b : Cusp.Strip.Point 2} {q₀ : Chart} {t₀ ε κ r l : ℝ} {z : Angles} {p : Slope}
    (h : Sheet u q₀ t₀ i ε (fun y : Icc a b => speed κ p (offset z y)))
    (hr : 0 < r) (left : a 0 = -r) (right : b 0 = r)
    (lo : ∀ j : Fin 2, a j.succ = 0) (up : ∀ j : Fin 2, b j.succ = 2*Real.pi)
    (hl : l ∈ Icc (a 0) (b 0))
    (sep : ∀ s ∈ Ico 0 h.T, ∀ y v : Icc a b, y.val 0 = l →
      (v.val 0 = a 0 ∨ v.val 0 = b 0) →
      h.q.J (h.F (atLabel s y)) < h.q.J (h.F (atLabel s v)))
    (near : ∀ s ∈ Ico 0 h.T, ∀ y : Icc a b, ContDiffAt ℝ ∞ (state h.q ∘ h.F) (atLabel s y))
    (bend : ∀ᶠ s in 𝓝[<] h.T, ∀ y : Icc a b,
      w.k < (jet [some 0,some 0] (state h.q ∘ h.F) (atLabel s y)).2.1.1)
    (crit : CriticalData w h.q t₀ h.T ε κ r z p) :
    AngularData w h.q t₀ h.T ε κ r z p := by
  refine ⟨crit.1,?_⟩
  filter_upwards [Ico_mem_nhdsLT h.pos,bend,crit.2] with s hs curve test
  intro x hx
  obtain ⟨y,_,coord,cos⟩ := History.angle_label lo up z hx hl
  let θ : Angles := fun j => y.val j.succ
  let Y := fun v : ℝ => (Fin.cases v θ : Cusp.Strip.Point 2)
  have mem (v : ℝ) (hv : v ∈ Icc (-r) r) : Y v ∈ Icc a b := by
    constructor
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,left] using hv.1
      | succ j => simpa [Y,θ] using y.property.1 j.succ
    · intro j
      cases j using Fin.cases with
      | zero => simpa [Y,right] using hv.2
      | succ j => simpa [Y,θ] using y.property.2 j.succ
  let f := liftedSpacing h.q t₀
  let t := Well.H κ s p x
  have agree (v : ℝ) (hv : v ∈ Icc (-r) r) :
      f (t,liftAngle z x,v) = h.q.J (h.F (atLabel s (Y v))) := by
    let y' : Icc a b := ⟨Y v,mem v hv⟩
    have same : angleFrom z y' = angleFrom z y := by
      funext j
      simp [angleFrom,y',Y,θ]
    have hc (j : Fin 2) : 0 < Real.cos (angleFrom z y' j) := by rw [same]; exact cos j
    have lt : liftAngle z x =
        fun j : Fin 2 => z j + Real.arcsin (Real.sin (y'.val j.succ-z j)) := by
      rw [← coord,← same]
      funext j
      fin_cases j <;> rfl
    have stamp : t = s * speed κ p (offset z y') := by
      unfold t
      rw [← coord,← same,History.well_time hc]
      rfl
    change f (t,liftAngle z x,y'.val 0) = h.q.J (h.F (atLabel s y'))
    rw [stamp,lt,h.clock]
    exact liftedSpacing_eq h.q t₀ crit.1 z y' hc _
  have sm (v : ℝ) (hv : v ∈ Icc (-r) r) :
      ContDiffAt ℝ 2 f (t,liftAngle z x,v) :=
    h.lift_smooth crit.1 lo up hs hx (by rwa [left,right])
  have strong (v : ℝ) (hv : v ∈ Icc (-r) r) :
      w.k < FullSchur.hess f (t,liftAngle z x,v) FullSine.ea FullSine.ea := by
    rw [lifted_bend_eq (s := s) (z := θ) hr hv (sm v hv) (near s hs ⟨Y v,mem v hv⟩) agree]
    exact curve ⟨Y v,mem v hv⟩
  have hl' : l ∈ Icc (-r) r := by rwa [← left,← right]
  have edge (v) (hv : v ∈ Icc (-r) r) (ev : v = a 0 ∨ v = b 0) :
      f (t,liftAngle z x,l) < f (t,liftAngle z x,v) := by
    rw [agree l hl',agree v hv]
    exact sep s hs ⟨Y l,mem l hl'⟩ ⟨Y v,mem v hv⟩ rfl ev
  have lr := neg_le_self hr.le
  exact ⟨History.edge_of_low w.bend hl' sm strong
    (edge _ (left_mem_Icc.mpr lr) (.inl left.symm))
    (edge _ (right_mem_Icc.mpr lr) (.inr right.symm)),strong,test x hx⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
