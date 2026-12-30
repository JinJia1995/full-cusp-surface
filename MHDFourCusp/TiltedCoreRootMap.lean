import MHDFourCusp.TiltedCartesianTraceWords

/-! Recover the pulled position of a core sample from its physical
pressure root. The map is injective on each fixed cut, even without a
global lower bound for the lapse. -/
set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
open Cusp Set
open Divergence (dt)
open PressureRows (Chart db label)

theorem clockMap_space (a : ℝ) (g : Point → ℝ) (z : Point) :
    Cartesian.spaceProj 2 (clockMap a g z) = Cartesian.spaceProj 2 z := by
  have hdt : Cartesian.spaceProj 2 dt = 0 := by
    funext j
    simp [Cartesian.spaceProj,dt,Cartesian.e]
  simp only [clockMap,map_add,map_smul,hdt,smul_zero,add_zero]

theorem clockMap_inj_same_cut (a : ℝ) (g : Point → ℝ) {x y : Point}
    (ht : Cartesian.time 2 x = Cartesian.time 2 y)
    (h : clockMap a g x = clockMap a g y) : x = y := by
  have hx := congrArg (Cartesian.spaceProj 2) h
  rw [clockMap_space,clockMap_space] at hx
  calc
    x = GraphVector.event (Cartesian.time 2 x) (Cartesian.spaceProj 2 x) :=
      (GraphVector.event_of_point x).symm
    _ = y := by rw [ht,hx,GraphVector.event_of_point]

/-- A physical root on the old pressure band is precisely a sample
of the pulled chart above that spatial point. The chart is not
re-inverted in an auxiliary time coordinate. -/
theorem pulled_core_sample_from_physical_root (q : Chart)
    (a : ℝ) (g : Point → ℝ) (s : ℝ) (x : GraphVector.Space) {z : Point}
    (hg : ∀ w (r : ℝ), g (w+r • db) = g w)
    (ht : Cartesian.time 2 z = s)
    (h : q.graph (clockMap a g z) =
      GraphVector.event (a+s*g (GraphVector.event s x)) x) :
    map (q.Φ ∘ clockMap a g) z = GraphVector.event s x := by
  apply clockMap_inj_same_cut a g
  · have hdb : Cartesian.time 2 db = 0 := by
      simp [Cartesian.time, db, Divergence.dx, Cartesian.e]
    rw [show Cartesian.time 2 (GraphVector.event s x) = s from GraphVector.clock_event s x]
    change Cartesian.time 2 (z + (q.Φ (clockMap a g z)-label z) • db) = s
    rw [map_add,map_smul,hdb,smul_zero,add_zero,ht]
  · rw [clockMap_graph_position q a g hg z, clockMap_event a g s x]
    exact h

end MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace
#print axioms MHDFourCusp.MHD.PressureWord.Ordinary.CoreTrace.pulled_core_sample_from_physical_root
