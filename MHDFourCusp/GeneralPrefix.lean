import MHDFourCusp.GeneralCompareData
import MHDFourCusp.RestartBound

/-!
# A smooth prefix with the physical constant at infinity
-/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General.Comparison
open Cusp PressureEnergy Set Filter Topology MeasureTheory Regional RegularCost
open Divergence (Field SolvesAt)
open CartesianEnergy
open scoped ContDiff
variable {R G T : ℝ → ℝ} {θ β ε r D B m L s F c : ℝ} {n N p P q k : ℕ}
  {τ : Family → ℝ} {U : PlaneRays.Profile} {V W : Field} {g ξ : Space → State}
  {d : PlaneBounds} {φ : ℝ → State}

structure Stage (β : ℝ) (R : ℝ → ℝ) (θ : ℝ) (g : Space → State) (V : Field) : Prop where
  time : θ ∈ Icc (0:ℝ) 1
  smooth : ContDiff ℝ ∞ V
  periodic : periodic V
  initial : ∀ z, V (event 0 z) = g z
  solves : ∀ p, Closed R θ p → ∀ᶠ x in 𝓝 p, SolvesAt V x
  tail : ∃ D : ℝ, ∀ p, Closed R θ p → D < |axis p| → V p = background β

theorem Stage.restrict (u : Stage β R θ g V) (h : Region R) (hs : s ∈ Icc 0 θ) :
    Stage β R s g V := by
  have he (z) (hz : Closed R s z) : Closed R θ z :=
    ⟨hz.1,hz.2.trans (mul_le_mul_of_nonneg_right hs.2 (h.positive _))⟩
  obtain ⟨A,hA⟩ := u.tail
  exact ⟨⟨hs.1,hs.2.trans u.time.2⟩,u.smooth,u.periodic,u.initial,
    fun z hz => u.solves z (he z hz),A,fun z hz => hA z (he z hz)⟩

theorem closed_buf (hr : Roof ε G R) (ht : θ ∈ Icc (0:ℝ) 1) {p : Point}
    (hy : Closed R θ p) : Buffered G ε (planeProj p) := by
  exact below_closed ⟨hy.1,(hy.2.trans
    (mul_le_of_le_one_left (hr.positive _) ht.2)).trans_lt (hr.margin _)⟩

theorem lift_tail (ref : General.Reference N n β φ ε B L d τ G T U) (hG : ∀ y, G y ≤ d.L/ε)
    (hr : Roof ε G R) (ht : θ ∈ Icc (0:ℝ) 1) {p : Point} (hy : Closed R θ p)
    (hz : d.D+2*(d.L/ε) < |axis p|) : planeLift U p = background β := by
  have hb := closed_buf hr ht hy
  refine ref.tail _ (ref.present _ hb) ?_
  have hl : (planeProj p).1 ≤ d.L/ε :=
    ((le_add_of_nonneg_right (half_pos (pow_pos ref.amplitude.1 50)).le).trans hb.2).trans (hG _)
  change d.D+2*(planeProj p).1 < |axis p|
  linarith only [hl,hz]

theorem Stage.attained (v : Stage β R θ g V) (hr : Roof ε G R)
    (ref : General.Reference N n β φ ε B L d τ G T U)
    (hG : ∀ y, G y ≤ d.L/ε) (N : ℕ) :
    Attained N R θ V (planeLift U) := by
  have hs : under R θ (fun z => ContDiffAt ℝ ∞ (V-planeLift U) z) :=
    fun t ht y hy => v.smooth.contDiffAt.sub
      (lift_smooth ref hr.toInterior v.time t ht y hy)
  refine ⟨v.time,fun _ _ _ _ => v.smooth.contDiffAt,
    fun t ht y _ => v.solves _ (hr.toRegion.closed ht y),v.periodic,
    modulus_of_jets N hr.toRegion hs ?_⟩
  obtain ⟨A,hd⟩ := v.tail
  obtain ⟨B,hb⟩ := hr.horizontal_tail v.time (max A (d.D+2*(d.L/ε)))
  refine ⟨B,?_⟩
  intro t ht z _ hz k α
  rw [axis_push,axis_event] at hz
  have hx := hb t ht z hz
  rw [push_event]
  apply horizontal_zero _ _ α
  · exact hx.mono fun y hy => v.smooth.contDiffAt.sub
      (physical ref.regular (ref.present _ (closed_buf hr v.time hy.1))).1
  · filter_upwards [hx] with y hy
    have hy' := max_lt_iff.mp hy.2
    rw [Pi.sub_apply,hd _ hy.1 (by rw [axis_event]; exact hy'.1),
      lift_tail ref hG hr v.time hy.1 (by rw [axis_event]; exact hy'.2),sub_self]

end MHDFourCusp.MHD.General.Comparison
end
#print axioms MHDFourCusp.MHD.General.Comparison.Stage.restrict
#print axioms MHDFourCusp.MHD.General.Comparison.closed_buf
#print axioms MHDFourCusp.MHD.General.Comparison.lift_tail
#print axioms MHDFourCusp.MHD.General.Comparison.Stage.attained
