import MHDFourCusp.TiltedMovingShort

/-!
# Uniform contact slopes on a closed speed patch
-/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Args)
open scoped ContDiff

/-- Only the speed, on a closed part of its smooth domain, is used
in the position law. The direction and the row may be rescaled. -/
structure SpeedPatch where
  speed : Args → ℝ
  region : Set Args
  closed : IsClosed region
  smooth : ∀ y ∈ region, ContDiffAt ℝ ∞ speed y

def placeRate (p : SpeedPatch) (x : Values) : Angles →L[ℝ] ℝ :=
  p.speed (pressureArgs x.2.1) • timeSlope x + x.1 • rowAt x.2.2.2.1

theorem slopes_at (p : SpeedPatch) {x : Values} (ht : 0 < -x.2.2.1.1) (hk : 0 < x.2.2.1.2.2)
    (near : pressureArgs x.2.1 ∈ p.region) :
    ContDiffAt ℝ ∞ timeSlope x ∧ ContDiffAt ℝ ∞ labelSlope x ∧
      ContDiffAt ℝ ∞ (placeRate p) x := by
  have full : ContDiffAt ℝ ∞ (fun v : Values => v) x := contDiffAt_id
  have j := full.snd.snd.fst
  have k := full.snd.snd.snd
  have arg : ContDiffAt ℝ ∞ (fun y : Values => pressureArgs y.2.1) x :=
    full.snd.fst.fst.prodMk full.snd.fst.snd.fst.snd
  have time : ContDiffAt ℝ ∞ timeSlope x :=
    (j.fst.neg.inv ht.ne').smul (rowAt_regular k.snd.fst)
  have neg : -x.2.2.1.2.2 ≠ 0 := neg_ne_zero.mpr hk.ne'
  exact ⟨time,(j.snd.snd.neg.inv neg).smul ((j.snd.fst.smul time).add
    (full.fst.smul (rowAt_regular k.snd.snd))),
    (((p.smooth _ near).comp (f := fun y : Values => pressureArgs y.2.1) x arg).smul time).add
      (full.fst.smul (rowAt_regular k.fst))⟩

theorem rate_cost (p : SpeedPatch) (i : Family) {k : ℝ} (hk : 0 < k) (B : ℝ) :
    ∃ H ≥ (0:ℝ), ∀ x : Values, ‖x‖ ≤ B →
      pressureArgs x.2.1 ∈ p.region →
      clockFactor i ≤ -x.2.2.1.1 → k ≤ x.2.2.1.2.2 →
      ContDiffAt ℝ ∞ timeSlope x ∧ ContDiffAt ℝ ∞ labelSlope x ∧
      ContDiffAt ℝ ∞ (placeRate p) x ∧
      (∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j timeSlope x‖ ≤ H) ∧
      (∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j labelSlope x‖ ≤ H) ∧
      (∀ j : ℕ, j ≤ 10 → ‖iteratedFDeriv ℝ j (placeRate p) x‖ ≤ H) := by
  let S := {x : Values | pressureArgs x.2.1 ∈ p.region ∧
                clockFactor i ≤ -x.2.2.1.1 ∧ k ≤ x.2.2.1.2.2}
  have closed : IsClosed S := by
    have cont : Continuous (fun x : Values => pressureArgs x.2.1) := by
      unfold pressureArgs
      fun_prop
    have fall : Continuous (fun x : Values => -x.2.2.1.1) := by fun_prop
    have bend : Continuous (fun x : Values => x.2.2.1.2.2) := by fun_prop
    exact (p.closed.preimage cont).inter
      ((isClosed_le continuous_const fall).inter (isClosed_le continuous_const bend))
  let R := Metric.closedBall 0 B ∩ S
  have compact : IsCompact R := (isCompact_closedBall _ _).inter_right closed
  have smooth (x) (hx : x ∈ R) := slopes_at p
    ((clockFactor_pos i).trans_le hx.2.2.1) (hk.trans_le hx.2.2.2) hx.2.1
  obtain ⟨H₁,t⟩ := Products.finite_cost compact (fun x hx => (smooth x hx).1) 10
  obtain ⟨H₂,l⟩ := Products.finite_cost compact (fun x hx => (smooth x hx).2.1) 10
  obtain ⟨H₃,r⟩ := Products.finite_cost compact (fun x hx => (smooth x hx).2.2) 10
  refine ⟨max H₁ (max H₂ H₃),t.pos.trans (le_max_left _ _),?_⟩
  intro x size arg fall bend
  have mem : x ∈ R := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using size,
    arg,fall,bend⟩
  exact ⟨t.smooth _ mem,l.smooth _ mem,r.smooth _ mem,
    fun j hj => (t.bound _ mem _ hj).trans (le_max_left _ _),
    fun j hj => (l.bound _ mem _ hj).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j hj => (r.bound _ mem _ hj).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.slopes_at
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof.rate_cost
