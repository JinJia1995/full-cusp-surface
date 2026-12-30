import MHDFourCusp.TiltedMovingPositionBound
import MHDFourCusp.TiltedMovingCurl

/-!
# Rescaled contact velocities

Input variables are evaluated in the physical chart before taking
the trace. The time rate J_t is divided by ε. The three tilt rows
K, K_b and K_bb are divided by ε^30. The laws below are smooth on a
fixed compact set even at the closed parameter value ε = 0.
-/
set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 7800
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
open Cusp Set Filter Topology
open FullCover (Angles)
open FullSine (X et ea)
open PressureRows (Args)
open Collar (fixedEigen)
open scoped ContDiff

abbrev Values := ℝ × Q × (ℝ × ℝ × ℝ) × Angles × Angles × Angles

def sample (ε : ℝ) (T q : Angles → ℝ) (F : X → Q) (J : X → ℝ) (K : X → Angles)
    (z : Angles) : Values :=
  (ε,follow T q F z,
    ((ε⁻¹ • follow T q (fderiv ℝ J) z) et,
      follow T q (fderiv ℝ (fderiv ℝ J)) z et ea,
      follow T q (fderiv ℝ (fderiv ℝ J)) z ea ea),
    (ε^30)⁻¹ • follow T q K z,
    ((ε^30)⁻¹ • follow T q (fderiv ℝ K) z) ea,
    ((ε^30)⁻¹ • follow T q (fderiv ℝ (fderiv ℝ K)) z) ea ea)

def timeSlope (x : Values) : Angles →L[ℝ] ℝ :=
  (-x.2.2.1.1)⁻¹ • rowAt x.2.2.2.2.1

def labelSlope (x : Values) : Angles →L[ℝ] ℝ :=
  (-x.2.2.1.2.2)⁻¹ • (x.2.2.1.2.1 • timeSlope x + x.1 • rowAt x.2.2.2.2.2)

def placeSlope (i : Family) (x : Values) : Angles →L[ℝ] ℝ :=
  (fixedEigen i).speed (pressureArgs x.2.1) • timeSlope x + x.1 • rowAt x.2.2.2.1

theorem slopes_regular {x : Values} {i : Family} (ht : 0 < -x.2.2.1.1) (hk : 0 < x.2.2.1.2.2)
    (speed : ContDiffAt ℝ ∞ (fixedEigen i).speed (pressureArgs x.2.1)) :
    ContDiffAt ℝ ∞ timeSlope x ∧ ContDiffAt ℝ ∞ labelSlope x ∧
      ContDiffAt ℝ ∞ (placeSlope i) x := by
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
    ((speed.comp (f := fun y : Values => pressureArgs y.2.1) x arg).smul time).add
      (full.fst.smul (rowAt_regular k.fst))⟩

private theorem compact_price {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Values → E} {s : Set Values} (hs : IsCompact s) (sm : ∀ x ∈ s, ContDiffAt ℝ ∞ f x) :
    ∃ H ≥ (0:ℝ), ∀ x ∈ s, ∀ n : ℕ, n ≤ 9 → ‖iteratedFDeriv ℝ n f x‖ ≤ H := by
  let cost := fun x => ∑ j ∈ Finset.range 10, ‖iteratedFDeriv ℝ j f x‖
  have cont : ContinuousOn cost s := by
    refine continuousOn_finset_sum _ fun j _ x hx => ?_
    have order : (∞ : WithTop ℕ∞) + j ≤ ∞ :=
      WithTop.coe_le_coe.mpr (le_top (a := (⊤ : ℕ∞) + (j : ℕ∞)))
    exact ((sm x hx).iteratedFDeriv_right order).continuousAt.norm.continuousWithinAt
  obtain ⟨H,hH⟩ := hs.exists_bound_of_continuousOn cont
  refine ⟨max 0 H,le_max_left _ _,?_⟩
  intro x hx n hn
  have bound : ‖iteratedFDeriv ℝ n f x‖ ≤ cost x := Finset.single_le_sum
    (f := fun j => ‖iteratedFDeriv ℝ j f x‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (by omega))
  exact ((bound.trans (le_abs_self _)).trans (hH x hx)).trans (le_max_right _ _)

theorem slopes_price (i : Family) {k : ℝ} (hk : 0 < k) (B M : ℝ) :
    ∃ H ≥ (0:ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x : Values, ‖x‖ ≤ B →
      dist (pressureArgs x.2.1) (MHD.rest,0) ≤ ε^5+M*ε →
      clockFactor i ≤ -x.2.2.1.1 → k ≤ x.2.2.1.2.2 →
      ContDiffAt ℝ ∞ timeSlope x ∧ ContDiffAt ℝ ∞ labelSlope x ∧
      ContDiffAt ℝ ∞ (placeSlope i) x ∧
      (∀ j : ℕ, j ≤ 9 → ‖iteratedFDeriv ℝ j timeSlope x‖ ≤ H) ∧
      (∀ j : ℕ, j ≤ 9 → ‖iteratedFDeriv ℝ j labelSlope x‖ ≤ H) ∧
      (∀ j : ℕ, j ≤ 9 → ‖iteratedFDeriv ℝ j (placeSlope i) x‖ ≤ H) := by
  let restPoint : Args := (MHD.rest,0)
  have good : ∀ᶠ y : Args in 𝓝 restPoint, ContDiffAt ℝ ∞ (fixedEigen i).speed y :=
    (Terminal.fixedSelection i).branch.smooth.mono fun _ h => h.1
  obtain ⟨δ,hδ,near⟩ := Metric.eventually_nhds_iff.mp good
  let S := {x : Values | dist (pressureArgs x.2.1) restPoint ≤ δ/2 ∧
                clockFactor i ≤ -x.2.2.1.1 ∧ k ≤ x.2.2.1.2.2}
  have closed : IsClosed S := by
    have cont : Continuous (fun x : Values => dist (pressureArgs x.2.1) restPoint) := by
      unfold pressureArgs
      fun_prop
    have fall : Continuous (fun x : Values => -x.2.2.1.1) := by fun_prop
    have bend : Continuous (fun x : Values => x.2.2.1.2.2) := by fun_prop
    exact (isClosed_le cont continuous_const).inter
      ((isClosed_le continuous_const fall).inter (isClosed_le continuous_const bend))
  let R := Metric.closedBall 0 B ∩ S
  have compact : IsCompact R := (isCompact_closedBall _ _).inter_right closed
  have smooth (x) (hx : x ∈ R) := slopes_regular
    ((clockFactor_pos i).trans_le hx.2.2.1) (hk.trans_le hx.2.2.2)
    (near (hx.2.1.trans_lt (half_lt_self hδ)))
  obtain ⟨H₁,h₁,t⟩ := compact_price compact (fun x hx => (smooth x hx).1)
  obtain ⟨H₂,_,l⟩ := compact_price compact (fun x hx => (smooth x hx).2.1)
  obtain ⟨H₃,_,p⟩ := compact_price compact (fun x hx => (smooth x hx).2.2)
  refine ⟨max H₁ (max H₂ H₃),h₁.trans (le_max_left _ _),?_⟩
  have fee : ∀ᶠ ε : ℝ in 𝓝 0, ε^5+M*ε < δ/2 :=
    (show ContinuousAt (fun x : ℝ => x^5+M*x) 0 by fun_prop).eventually_lt continuousAt_const
      (by simpa using half_pos hδ)
  filter_upwards [fee.filter_mono nhdsWithin_le_nhds] with ε he
  intro x size arg fall bend
  have mem : x ∈ R := ⟨by simpa only [Metric.mem_closedBall,dist_zero_right] using size,
    arg.trans he.le,fall,bend⟩
  have sm := smooth x mem
  exact ⟨sm.1,sm.2.1,sm.2.2,
    fun j hj => (t x mem _ hj).trans (le_max_left _ _),
    fun j hj => (l x mem _ hj).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun j hj => (p x mem _ hj).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

#print axioms slopes_regular
#print axioms slopes_price
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.Roof
end
