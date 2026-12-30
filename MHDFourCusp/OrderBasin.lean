import MHDFourCusp.GeneralMinimum

/-!
# Strict gap outside a small interval and strict convexity inside it
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.General.Prescribed
open Cusp Filter Set Topology
open scoped ContDiff

open Localization (Minimum)
variable {f g : ℝ → ℝ} {a τ D r η : ℝ}

theorem outside_gap (h : Minimum f a τ) (hs : ∀ x, D < |x| → f x = 0) (hr : 0 < r) :
    ∃ κ > (0:ℝ), ∀ x ∉ Metric.ball a r, κ ≤ f x - f a := by
  obtain ⟨κ,hκ,low⟩ := uniform_positive
    (f := fun x => f x - f a)
    ((isCompact_Icc (a := -D) (b := D)).diff (Metric.isOpen_ball (x := a) (ε := r)))
    (h.smooth.continuous.sub continuous_const).continuousOn
    (fun x hx => sub_pos.mpr (h.strict x (fun eq => hx.2 (eq.symm ▸ Metric.mem_ball_self hr))))
  refine ⟨min κ (-f a),lt_min hκ (neg_pos.mpr h.negative),?_⟩
  intro x hx
  rcases le_or_gt |x| D with le|gt
  · exact (min_le_left _ _).trans (low x ⟨abs_le.mp le,hx⟩)
  · rw [hs x gt,zero_sub]
    exact min_le_right _ _

/-- A deeper value is attained inside the ball, where the derivative is
strictly increasing. This argument needs no support bound on g. -/
theorem inner_minimum (hg : ContDiff ℝ ∞ g) (hr : 0 < r)
    (low : g a < 0) (far : ∀ x ∉ Metric.ball a r, g a < g x)
    (curv : ∀ x ∈ Metric.ball a r, 0 < deriv (deriv g) x) :
    ∃ b ∈ Metric.ball a r, Minimum g b (1 / (-g b)) := by
  have mem := Metric.mem_closedBall_self (x := a) hr.le
  obtain ⟨b,hb,minB⟩ := (isCompact_closedBall a r).exists_isMinOn
    ⟨a,mem⟩ hg.continuous.continuousOn
  have le (x : ℝ) : g b ≤ g x := by
    by_cases hx : x ∈ Metric.ball a r
    · exact minB (Metric.ball_subset_closedBall hx)
    · exact (minB mem).trans (far x hx).le
  have inner (x : ℝ) (hx : g x ≤ g b) : x ∈ Metric.ball a r :=
    Classical.byContradiction fun he => (not_le.mpr (far x he)) (hx.trans (le a))
  have zero (x : ℝ) (hx : g x ≤ g b) : deriv g x = 0 := by
    have hm : IsLocalMin g x := Eventually.of_forall fun y => hx.trans (le y)
    exact hm.deriv_eq_zero
  have pos := inner b le_rfl
  have mono : StrictMonoOn (deriv g) (Metric.ball a r) :=
    strictMonoOn_of_deriv_pos (convex_ball _ _)
      (contDiff_infty_iff_deriv.mp hg).2.continuous.continuousOn
      (fun x hx => curv x (interior_subset hx))
  refine ⟨b,pos,hg,(le a).trans_lt low,?_,zero _ le_rfl,curv b pos,rfl⟩
  intro x hx
  exact lt_of_not_ge fun e => hx (mono.injOn (inner x e) pos
    ((zero x e).trans (zero b le_rfl).symm))

end MHDFourCusp.MHD.General.Prescribed
end

#print axioms MHDFourCusp.MHD.General.Prescribed.outside_gap
#print axioms MHDFourCusp.MHD.General.Prescribed.inner_minimum
