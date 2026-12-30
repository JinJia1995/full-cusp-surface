import MHDFourCusp.GraphDomain
import MHDFourCusp.RegularDevelopment
import MHDFourCusp.TiltedContactSpacelike

/-!
# The greatest development in the specified state neighborhood

The propagation cone does not change when the admissible state set
is restricted. A covered subgraph with values in the smaller open
set gives a genuine development for that problem. Its greatest
development can be represented by the very same field, restricted
to the new union domain. No continuation outside the prescribed
neighborhood is used in the theorem about this new domain.
-/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHD (State)
open scoped ContDiff

variable {W : Set State} {g : Datum} {R : Height}

/-- Shrinking the set of allowed states leaves all coefficients and
the full eight-field physical cone unchanged. -/
def widen (K : Neighborhood W) (f : Development (problem W g)) :
    Development (problem MHD.Ω g) where
  dom := f.dom
  sol := f.sol
  nonneg := f.nonneg
  relative := f.relative
  initial := f.initial
  segment := f.segment
  periodic := f.periodic
  shift := f.shift
  safe := fun _ hx => K.pressure (f.safe hx)
  trace := f.trace
  smooth := f.smooth
  solves := f.solves
  complete := f.complete

variable {u : Development (problem MHD.Ω g)}

theorem regular_of_safe (K : Neighborhood W)
    (inside : under R ⊆ u.dom) (safe : MapsTo u.sol (under R) W) :
    Regular W g R u.sol := by
  refine ⟨safe,?_,fun i p hp => u.shift i p (inside hp),
    fun z hz => u.smooth z (inside hz),?_⟩
  · intro x y
    exact (u.trace _ (time_event (0:ℝ) x y)).trans (initial_value _ _ _ _)
  intro z hz ht
  exact (MHD.equations_iff (K.pressure (safe hz)) _ _).mp (u.solves z (inside hz) ht)

theorem safe_subgraph (K : Neighborhood W)
    (v : Development (problem W g)) (great : Greatest v)
    (adm : Admissible R) (inside : under R ⊆ u.dom) (safe : MapsTo u.sol (under R) W) :
    under R ⊆ v.dom :=
  (great ((regular_of_safe K inside safe).development K adm)).1

theorem same_field (K : Neighborhood W) (gu : Greatest u)
    (adm : Admissible R) (inside : under R ⊆ u.dom) (safe : MapsTo u.sol (under R) W) :
    ∃ v : Development (problem W g), Greatest v ∧ v.dom = unionDom (problem W g) ∧
      v.sol = u.sol ∧ v.dom ⊆ u.dom ∧ under R ⊆ v.dom := by
  let f := (regular_of_safe K inside safe).development K adm
  obtain ⟨d,gd,union,_⟩ := maximal K.openSet K.pressure f
  obtain ⟨sub,agree⟩ := gu (widen K d)
  have less : d.dom ⊆ u.dom := sub
  have eq : EqOn u.sol d.sol d.dom := agree
  let v : Development (problem W g) := {
    dom := d.dom
    sol := u.sol
    nonneg := d.nonneg
    relative := d.relative
    initial := d.initial
    segment := d.segment
    periodic := d.periodic
    shift := fun i z hz => u.shift i z (less hz)
    safe := fun _ hz => (eq hz).symm ▸ d.safe hz
    trace := u.trace
    smooth := fun z hz => u.smooth z (less hz)
    solves := fun z hz => u.solves z (less hz)
    complete := by
      intro γ a b ha hab arc mem
      exact inherit_endpoint d.relative d.complete ha hab arc (mem (right_mem_Ioc.mpr hab)) eq }
  refine ⟨v,?_,union,rfl,less,(gd f).1⟩
  intro w
  exact ⟨(gd w).1,(gu (widen K w)).2⟩

theorem fixed_state_ball :
    ∃ r c : ℝ, c < r ∧ MHD.CartesianEnergy.Ball c ∧ Neighborhood (Metric.ball MHD.rest r) ∧
      ∀ R : Height, Admissible R → ∀ z (u : State), u ∈ Metric.ball MHD.rest r →
        ∀ v : State, 1/128*‖v‖^2 ≤ MHD.metric u v v -
          ∑ j : Fin 3, fderiv ℝ (top R) z (MHD.Divergence.dx j) *
            MHD.metric u (MHD.symbol j u v) v := by
  obtain ⟨c,ball⟩ := MHD.CartesianEnergy.exists_ball
  obtain ⟨r,hr,_,space⟩ := spacelike_ball
  obtain ⟨s,hs,neighborhood⟩ := neighborhood_exists
  let b := min c (min r s)
  have pos : 0 < b := lt_min ball.pos (lt_min hr hs)
  have part := Metric.closedBall_subset_closedBall (x := MHD.rest)
    ((half_lt_self pos).le.trans (min_le_left _ _))
  have small := Metric.ball_subset_ball (x := MHD.rest)
    (show b ≤ s from (min_le_right _ _).trans (min_le_right _ _))
  have inner := Metric.closedBall_subset_closedBall (x := MHD.rest)
    (show b ≤ r from (min_le_right _ _).trans (min_le_left _ _))
  refine ⟨b,b/2,half_lt_self pos,
    ⟨half_pos pos,fun u hu => ball.safe u (part hu),part.trans ball.oblique,
      fun ε ξ u hu => ball.speed ε ξ u (part hu)⟩,
    ⟨Metric.isOpen_ball,small.trans neighborhood.safe,?_⟩,?_⟩
  · exact fun g u hu => neighborhood.speed g u (small hu)
  exact fun R adm z u hu => space R adm z u (inner (Metric.ball_subset_closedBall hu))

end MHDFourCusp.Cauchy
end
#print axioms MHDFourCusp.Cauchy.same_field
#print axioms MHDFourCusp.Cauchy.fixed_state_ball
