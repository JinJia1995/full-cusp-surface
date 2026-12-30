import MHDFourCusp.GeneralPencilBounds

/-!
# One coefficient bound for all the background values in a spectral neighborhood
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Set Filter Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open PressureRows (Chart Eigen Axis db dy)
open CartesianEnergy (perturbedProblem asDatum)
open scoped ContDiff
variable {S : Set State} {g : Cauchy.Datum} {u : Development (Cauchy.problem S g)}
    {ε t₀ κ r c k A : ℝ} {a b : Strip.Point 2} {q q₀ : Chart} {i : Family} {w : Budget}
    {T : Angles → ℝ} {Y : Angles → Point}
open MHDFourCusp.Terminal.EntranceCell (Spectral)
open PressureRows (Args)
variable {U : State} {e : Eigen} {H L : ℝ}

theorem branch_cost (hr : 0 < r)
    (live : ∀ x ∈ Metric.closedBall (U,0) r, Spectral e x) :
    ∃ H, BranchBounds e U r H := by
  let K := Metric.closedBall (U,(0 : PressureRows.Slopes)) r
  have hk : IsCompact K := isCompact_closedBall _ _
  have speed : ContinuousOn e.speed K :=
    fun x hx => (live x hx).speed.continuousAt.continuousWithinAt
  have col : ContinuousOn e.vector K :=
    fun x hx => (live x hx).vector.continuousAt.continuousWithinAt
  have der : ContinuousOn (fderiv ℝ e.vector) K :=
    fun x hx => ((live x hx).vector.fderiv_right (m := ∞)
      (by simp)).continuousAt.continuousWithinAt
  have mat : ContinuousOn e.M K := by
    intro x hx
    have c : ContinuousAt e.M x :=
      (pencil_smooth x.1 (live x hx).domain x.2).continuousAt.sub
        ((live x hx).speed.continuousAt.smul continuousAt_const)
    exact c.continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn speed
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn col
  obtain ⟨D,hD⟩ := hk.exists_bound_of_continuousOn der
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn mat
  have all : ∀ᶠ H : ℝ in atTop, ∀ j : Axis, ∀ x ∈ K, ‖MHD.transverse j x.1‖ ≤ H := by
    apply eventually_all.mpr
    intro j
    have cont : ContinuousOn (fun x : Args => MHD.transverse j x.1) K := by
      intro x hx
      exact ((symbol_smooth j.succ (live x hx).domain).continuousAt.comp
        (f := fun v : Args => v.1) (continuousAt_fst (p := x))).continuousWithinAt
    obtain ⟨L,hL⟩ := hk.exists_bound_of_continuousOn cont
    exact (eventually_ge_atTop L).mono fun _ le x hx => (hL x hx).trans le
  obtain ⟨H,hH,hB',hC',hD',hM',row,side⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and ((eventually_ge_atTop B).and ((eventually_ge_atTop C).and
      ((eventually_ge_atTop D).and ((eventually_ge_atTop M).and
        ((eventually_ge_atTop ‖e.ℓ‖).and all)))))).exists
  refine ⟨H,hr,hH,row,live,fun x hx => ?_,fun x hx => (hC x hx).trans hC',
    fun x hx => (hM x hx).trans hM',side,?_⟩
  · rw [← Real.norm_eq_abs]
    exact (hB x hx).trans hB'
  intro x hx y hy
  rw [dist_eq_norm]
  exact (convex_closedBall _ _).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => (live z hz).vector.differentiableAt (by simp))
    (fun z hz => (hD z hz).trans hD') hy hx

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.branch_cost
