import MHDFourCusp.FourSurfaces
import MHDFourCusp.ConeSpeed
import MHDFourCusp.Divergence

/-!
# A solution below a graph gives a development

The speed is at most 7/4 in the maximum norm. The slope 9/16 leaves
room for a perturbation of the plane slope 1/2. The product is 63/64.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Set
open scoped Topology
noncomputable section

structure Neighborhood (W : Set MHD.State) : Prop where
  openSet : IsOpen W
  safe : W ⊆ MHD.oblique
  speed : ∀ (g : Datum) (u : MHD.State), u ∈ W → ∀ w ∈ (problem W g).B u, ‖w‖ ≤ 7/4

theorem neighborhood_exists :
    ∃ r : ℝ, 0 < r ∧ Neighborhood (Metric.ball MHD.rest r) := by
  obtain ⟨r,hr,safe,_,_,bound⟩ := MHD.ConeSpeed.fixed_MHD_cone
  exact ⟨r, hr, Metric.isOpen_ball, Metric.ball_subset_closedBall.trans safe,
    fun g => (bound g).2⟩

variable {W : Set MHD.State} {g : Datum} {R : Height} {u : Field}

theorem Neighborhood.pressure (h : Neighborhood W) : W ⊆ MHD.Ω :=
  fun _ hu => (h.safe hu).1

def shift (i : Fin 2) (p : Space 2) := p + (2 * Real.pi) • e (some i.succ)

@[simp] theorem shift_time (i : Fin 2) (p : Space 2) :
    time 2 (shift i p) = time 2 p := by
  simp [shift, Cartesian.time, e]

structure Admissible (R : Height) : Prop where
  positive : ∀ x y, 0 < R x y
  periodic : ∀ i p, top R (shift i p) = top R p
  slope : ∀ p q, top R p - top R q ≤ 9/16 * dist p q

theorem Admissible.flat {T : ℝ} (hT : 0 < T) : Admissible (fun _ _ => T) :=
  ⟨fun _ _ => hT, fun _ _ => rfl, fun p q => by
    simp only [top, sub_self]
    positivity⟩

theorem Admissible.continuous (h : Admissible R) : Continuous (top R) := by
  apply LipschitzWith.continuous (K := 9/16)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [Real.dist_eq]
  norm_num
  exact abs_sub_le_iff.mpr ⟨h.slope p q, (dist_comm q p) ▸ h.slope q p⟩

theorem Admissible.relative (h : Admissible R) : IsOpen (downstairs (under R)) := by
  have eq : downstairs (under R) = {p | time 2 p < top R p} := by
    ext p
    exact ⟨fun h' => h'.elim (fun hn => lt_trans hn (h.positive _ _)) And.right,
      fun ht => (lt_or_ge (time 2 p) 0).imp_right (fun hs => ⟨hs, ht⟩)⟩
  rw [eq]
  exact isOpen_lt (time 2).continuous h.continuous

/-- Ordinary local PDE assertions on a subgraph. Causal completeness
and maximality will follow separately. -/
structure Regular (W : Set MHD.State) (g : Datum) (R : Height) (u : Field) : Prop where
  safe : MapsTo u (under R) W
  trace : ∀ x y, u (event 0 x y) = g x y
  periodic : ∀ i p, p ∈ under R → u (shift i p) = u p
  smooth : ∀ p ∈ under R, ContDiffWithinAt ℝ 1 u (world 2) p
  physical : ∀ p ∈ under R, 0 < time 2 p →
    ∀ k, MHD.physical (u p) (fderiv ℝ u p MHD.Divergence.dt) (MHD.Divergence.spatial u p) k = 0

def Regular.development (h : Regular W g R u) (K : Neighborhood W) (A : Admissible R) :
    Development (problem W g) where
  dom := under R
  sol := u
  nonneg := fun _ hp => hp.1
  relative := A.relative
  initial := by
    intro p hp
    exact ⟨hp.ge, hp.trans_lt (A.positive _ _)⟩
  segment := by
    intro p hp s hs
    simp only [under, mem_setOf_eq, top, vertical, time_event, long_event, transverse_event]
    exact ⟨hs.1, hs.2.trans_lt hp.2⟩
  periodic := by
    intro i p
    change shift i p ∈ under R ↔ _
    simp only [under, mem_setOf_eq, shift_time, A.periodic]
  shift := h.periodic
  safe := h.safe
  trace := by
    intro p hp
    have he : event 0 (longitudinal 2 p) (transverse p) = p := by
      rw [← hp, event_coordinates]
    exact (congrArg u he).symm.trans (h.trace _ _)
  smooth := h.smooth
  solves := fun p hp ht => (MHD.equations_iff (K.pressure (h.safe hp))
    (fderiv ℝ u p MHD.Divergence.dt) (MHD.Divergence.spatial u p)).mpr (h.physical p hp ht)
  complete := complete_below_graph (top R) (by norm_num : (0:ℝ) < 7/4)
    (by norm_num : (0:ℝ) ≤ 9/16) (by norm_num) A.slope
    (fun _ h₀ ht => K.speed g _ (h.safe ⟨h₀,ht⟩))

theorem Regular.lift_to_maximal (h : Regular W g R u) (K : Neighborhood W)
    (A : Admissible R) :
    ∃ d : Development (problem W g), Greatest d ∧ d.dom = unionDom (problem W g) ∧
      under R ⊆ d.dom ∧ EqOn d.sol u (under R) := by
  let f := h.development K A
  obtain ⟨d,hd,he,_⟩ := maximal K.openSet K.pressure f
  exact ⟨d, hd, he, hd f⟩

/-- The input for nonemptiness may simply be a regular short slab. -/
theorem from_short_slab {T : ℝ} (ht : 0 < T) (K : Neighborhood W)
    (h : Regular W g (fun _ _ => T) u) :
    ∃ d : Development (problem W g), Greatest d ∧ d.dom = unionDom (problem W g) ∧
      ∀ f : Development (problem W g), Greatest f →
        d.dom = f.dom ∧ EqOn d.sol f.sol d.dom := by
  obtain ⟨d, hd, he, _, uniq⟩ := maximal K.openSet K.pressure
    (h.development K (Admissible.flat ht))
  exact ⟨d, hd, he, uniq⟩

end
end MHDFourCusp.Cauchy
