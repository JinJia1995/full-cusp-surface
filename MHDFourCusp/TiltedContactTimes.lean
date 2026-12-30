import MHDFourCusp.TiltedChartFour
import MHDFourCusp.Timing
import MHDFourCusp.EntrancePeriodic

/-!
# Physical contact sets and absolute times

An impact can be recorded at any representative on the two-dimensional
torus. Both membership in the domain and membership in its closure are
transported to the prescribed angle. Hence the four actual point sets
lie in the frontier, and the earliest one bounds every complete slice
interval from above. The opposite inclusion on that slice needs a
separate covering argument.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
open Cusp Filter Set Topology
open FullBoundary (Problem Development)
open FullCover (Angles)
open FullAtlas (event transverse)
open PressureRows (Axis Chart)
open Cartesian (time longitudinal)
open MHDFourCusp.Cauchy (SurfaceData TimeOrder TorusPeriodic contacts Joined)

variable {P : Problem 2 State} {u : Development P} {q : Chart}
  {t₀ κ l h : ℝ} {T : Angles → ℝ} {X : Angles → Point}

/-- Moving between two lifts of the same angular point works also for
functions with values in Prop, e.g. the domain of a development. -/
theorem torus_phase_eq {E : Type*} {f : Angles → E}
    (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • (Pi.single j 1 : Angles)))
    {y z : Angles} (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = y j-z j) :
    f y = f z := by
  obtain ⟨n,hn⟩ := phase 0
  obtain ⟨m,hm⟩ := phase 1
  let a := (2*Real.pi) • (Pi.single (0 : Fin 2) 1 : Angles)
  let b := (2*Real.pi) • (Pi.single (1 : Fin 2) 1 : Angles)
  have eq : y - n • a - m • b = z := by
    funext j
    fin_cases j <;> simp [a,b,Pi.single_apply,zsmul_eq_mul] <;> linarith only [hn,hm]
  have free : f (y - n • a - m • b) = f y :=
    ((per 1).sub_zsmul_eq m).trans ((per 0).sub_zsmul_eq n)
  rw [eq] at free
  exact free.symm

theorem angle_transfer {E : Type*} (f : Point → E)
    (per : ∀ j : Axis, Function.Periodic f ((2*Real.pi) • Cartesian.e (some j.succ)))
    {p : Point} {z : Angles}
    (phase : ∀ j, ∃ n : ℤ, (n : ℝ)*(2*Real.pi) = p (some j.succ)-z j) :
    f p = f (event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) z) := by
  let g := fun y : Angles => f (event (Cartesian.time 2 p) (Cartesian.longitudinal 2 p) y)
  have perG (j : Axis) : Function.Periodic g ((2*Real.pi) • (Pi.single j 1 : Angles)) := by
    intro y
    change f (event _ _ (Terminal.turn j y)) = f (event _ _ y)
    rw [Terminal.turn_event]
    exact per j _
  have eq : g (FullAtlas.transverse p) = g z := torus_phase_eq perG phase
  simpa only [g,FullAtlas.event_coordinates] using eq

theorem closure_periodic (u : Development P) (j : Axis) :
    Function.Periodic (fun x => x ∈ closure u.dom)
      (P.period j • Cartesian.e (some j.succ)) := by
  let v := P.period j • Cartesian.e (some j.succ)
  have up : MapsTo (fun x => x+v) u.dom u.dom := fun x hx => (u.periodic j x).mpr hx
  have down : MapsTo (fun x => x-v) u.dom u.dom := by
    intro x hx
    apply (u.periodic j (x-v)).mp
    exact (sub_add_cancel x v).symm ▸ hx
  intro x
  apply propext
  constructor
  · intro hx
    have h := down.closure (continuous_id.sub continuous_const) hx
    simpa only [v,add_sub_cancel_right] using h
  · exact fun hx => up.closure (continuous_id.add continuous_const) hx

theorem impact_at_angle {y : Angles} {τ : ℝ} {p : Point}
    (per : ∀ j, P.period j = 2*Real.pi) (impact : Impact u q y τ p) :
    let x := event τ (Cartesian.longitudinal 2 p) y
    x ∈ frontier u.dom ∧ x ∉ u.dom := by
  obtain ⟨stamp,phase,front,out,_⟩ := impact
  have dom := angle_transfer (fun a => a ∈ u.dom)
    (fun j => by rw [← per j]; exact fun a => propext (u.periodic j a)) phase
  have cl := angle_transfer (fun a => a ∈ closure u.dom)
    (fun j => by rw [← per j]; exact closure_periodic u j) phase
  rw [stamp] at dom cl
  have no : event τ (Cartesian.longitudinal 2 p) y ∉ u.dom := fun hin => out (Eq.mpr dom hin)
  exact ⟨⟨Eq.mp cl front.1,fun hi => no (interior_subset hi)⟩,no⟩

theorem ContactGraph.absolute_continuous (g : ContactGraph u q t₀ κ l h T X) :
    Continuous (fun y => t₀+T y) := by
  have lip : LipschitzWith (4*κ*h).toNNReal T := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    rw [Real.dist_eq,dist_eq_norm]
    exact (g.slope y z).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact continuous_const.add lip.continuous

theorem ContactGraph.absolute_periodic (g : ContactGraph u q t₀ κ l h T X) :
    TorusPeriodic (fun y => t₀+T y) := by
  intro j y
  have eq : (Pi.single j (2 * Real.pi) : Angles) =
      (2*Real.pi) • (Pi.single j 1 : Angles) := by
    funext k
    by_cases h : k = j <;> simp [Pi.single_apply,h]
  rw [eq]
  exact congrArg (fun a => t₀+a) (g.periodic j y)

def absoluteTime (s : Family → ℝ) (S : Family → Angles → ℝ) : SurfaceData :=
  fun i y => s i + S i y

def absolutePosition (Y : Family → Angles → Point) : SurfaceData :=
  fun i y => Cartesian.longitudinal 2 (Y i y)

namespace FourGraphs
variable {q₀ : Family → Chart} {s : Family → ℝ} {ε d : ℝ}
  {S : Family → Angles → ℝ} {Y : Family → Angles → Point}
  (g : FourGraphs u q₀ s ε d S Y)
include g

theorem ordered : TimeOrder (absoluteTime s S) := g.order

theorem continuous_time (i : Family) : Continuous (absoluteTime s S i) := by
  obtain ⟨_,_,_,_,graph⟩ := g.graphs i
  exact graph.absolute_continuous

theorem periodic_time (i : Family) : TorusPeriodic (absoluteTime s S i) := by
  obtain ⟨_,_,_,_,graph⟩ := g.graphs i
  exact graph.absolute_periodic

theorem first : ∃ z, Joined.Minimum (absoluteTime s S) (absoluteTime s S Family.rightFast z) :=
  g.ordered.earliest (g.periodic_time _) (g.continuous_time _)

theorem strict_order {i j : Family} (h : i.index < j.index) :
    ∃ y z, (∀ w, absoluteTime s S j w ≤ absoluteTime s S j z) ∧
      absoluteTime s S j z < absoluteTime s S i y ∧ (∀ w, absoluteTime s S i y ≤ absoluteTime s S i w) :=
  g.ordered.separate h g.periodic_time g.continuous_time

theorem boundary_points (per : ∀ j, P.period j = 2*Real.pi) :
    contacts (absoluteTime s S) (absolutePosition Y) ⊆ frontier u.dom \ u.dom := by
  rintro _ ⟨i,y,rfl⟩
  obtain ⟨_,_,_,_,graph⟩ := g.graphs i
  exact impact_at_angle per (graph.touch y)

theorem first_excluded (per : ∀ j, P.period j = 2*Real.pi) (start : ∀ i, 0 < s i) :
    ∃ t > (0:ℝ), Joined.Minimum (absoluteTime s S) t ∧
      (∀ i y, t = absoluteTime s S i y → i = Family.rightFast) ∧
      ∀ b : ℝ, (∀ p, 0 ≤ Cartesian.time 2 p → Cartesian.time 2 p < b → p ∈ u.dom) → b ≤ t := by
  obtain ⟨z,hit⟩ := g.first
  obtain ⟨lo,hi,hlo,_,graph⟩ := g.graphs Family.rightFast
  have pos : 0 < absoluteTime s S Family.rightFast z :=
    add_pos (start _) (hlo.trans_le (graph.bounds z).1)
  refine ⟨_,pos,hit,fun _ _ e => g.ordered.first_family hit e,?_⟩
  intro b inside
  apply le_of_not_gt
  intro lt
  have out := (impact_at_angle per (graph.touch z)).2
  exact out (inside _ (by rw [FullAtlas.time_event]; exact pos.le)
    (by rw [FullAtlas.time_event]; exact lt))

end FourGraphs
end MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber
end

#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.impact_at_angle
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.FourGraphs.strict_order
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.FourGraphs.boundary_points
#print axioms MHDFourCusp.MHD.PressureWord.Top.Joint.Fiber.FourGraphs.first_excluded
