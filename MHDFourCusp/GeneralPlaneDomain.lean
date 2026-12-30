import MHDFourCusp.GeneralPlanePhysical
import MHDFourCusp.BroadGraph

/-!
# The exact first slice and roof for a general plane profile

No ordering assumption is made on the terminal times. Each minimizing
family contributes its full transverse copy to the first missing set.
At every other point of the closed slab there is a plane germ inside
the same greatest development.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10300
noncomputable section
namespace MHDFourCusp.MHD.General
open Cusp FullBoundary Set Filter Topology
open FullAtlas (event time_event event_coordinates)
open FullCover (Angles)
open Cartesian (time longitudinal)
open PlaneRays (Profile)
open PlaneFlow (Below)
open scoped ContDiff

variable {b ε l W L ρ : ℝ} {φ : ℝ → State} {V : Set State}
    {G : ℝ → ℝ} {U : Profile} {t a x : Family → ℝ}

structure PlaneDomain (v : Development (Cauchy.problem V (cauchyDatum b φ ε 0)))
    (G : ℝ → ℝ) (t x : Family → ℝ) (l : ℝ) : Prop where
  admissible : Cauchy.Admissible (fun y _ => G y)
  smooth : ContDiff ℝ ∞ G
  interior : Cauchy.under (fun y _ => G y) ⊆ v.dom
  regular : ∀ s y, s ∈ Ico 0 (G y) → Live v (s,y)
  face : ∀ y z, event (G y) y z ∉ v.dom ↔ ∃ i, y = x i
  frontier : ∀ y z, event (G y) y z ∈ frontier v.dom ↔ ∃ i, y = x i
  face_regular : ∀ y, (∀ i, y ≠ x i) → Live v (G y,y)
  lifespan : IsGreatest {s : ℝ | 0 ≤ s ∧ ∀ p, 0 ≤ time 2 p → time 2 p < s → p ∈ v.dom} l
  first : ∀ y z, event l y z ∉ v.dom ↔ ∃ i, l = t i ∧ y = x i
  first_regular : ∀ y, (∀ i, l = t i → y ≠ x i) → Live v (l,y)

variable {v : Development (Cauchy.problem V (cauchyDatum b φ ε 0))}

theorem Live.mem {s y : ℝ} (h : Live v (s,y)) (z : Angles) : event s y z ∈ v.dom := by
  obtain ⟨_,hv⟩ := h
  exact (hv z).1

theorem domain_of_envelope (env : Envelope t x l W (L/ε) G) (hw : 0 ≤ W)
    (reach : ReachBelow b φ ε W L t x) (hb : b ∈ fields) (safe : Slab.Safe ρ)
    (sub : Metric.ball (background b) ρ ⊆ V) (he : 0 < ε)
    (small : SmallUntil b φ ε ρ ((L+1)/ε)) (great : Greatest v)
    (hit : ∀ i, PlaneColumn v i U (t i) (a i) (x i)) :
    PlaneDomain v G t x l := by
  have window := div_lt_div_of_pos_right (lt_add_one L) he
  have inside (s y) (h : s ∈ Ico 0 (G y)) : Live v (s,y) :=
    small.live hb safe sub great (reach.interior env hw (s,y) h)
      (h.2.trans ((env.graph.bounds _).2.trans_lt window))
  have onTop (y) (h : ∀ i, y ≠ x i) : Live v (G y,y) :=
    small.live hb safe sub great (reach.face env hw h) ((env.graph.bounds _).2.trans_lt window)
  have under : Cauchy.under (fun y _ => G y) ⊆ v.dom := by
    intro p hp
    have mem := (inside (time 2 p) (Cartesian.longitudinal 2 p) hp).mem (FullAtlas.transverse p)
    rwa [event_coordinates] at mem
  have face (y z) : event (G y) y z ∉ v.dom ↔ ∃ i, y = x i := by
    constructor
    · intro missing
      refine Classical.byContradiction fun h => ?_
      exact missing ((onTop y (fun i eq => h ⟨i,eq⟩)).mem z)
    rintro ⟨i,rfl⟩
    rw [env.exactly hw i]
    exact ((hit i).front z).2
  have initial (y) (h : ∀ i, l = t i → y ≠ x i) : Live v (l,y) := by
    rcases (env.graph.bounds y).1.eq_or_lt with eq|lt
    · rw [eq]
      apply onTop
      intro i hi
      apply h i _ hi
      rw [eq,hi,env.exactly hw]
    exact inside l y ⟨env.positive.le,lt⟩
  refine ⟨env.graph.admissible env.positive,env.graph.smooth,under,inside,face,?_,onTop,?_,?_,initial⟩
  · intro y z
    constructor
    · intro edge
      apply (face y z).mp
      intro live
      have pos : 0 < time 2 (event (G y) y z) := by
        rw [time_event]
        exact env.positive.trans_le (env.graph.bounds y).1
      exact edge.2 (mem_interior_iff_mem_nhds.mpr (v.nhds_of_pos live pos))
    rintro ⟨i,rfl⟩
    rw [env.exactly hw i]
    exact ((hit i).front z).1
  · refine ⟨⟨env.positive.le,?_⟩,?_⟩
    · intro p hp ht
      exact under ⟨hp,ht.trans_le (env.graph.bounds (Cartesian.longitudinal 2 p)).1⟩
    intro s hs
    obtain ⟨i,hi⟩ := env.minimum.2
    refine le_of_not_gt fun late => ?_
    have live := hs.2 (event (t i) (x i) 0)
      (by rw [time_event,← hi]; exact env.positive.le)
      (by rw [time_event,← hi]; exact late)
    exact ((hit i).front 0).2 live
  · intro y z
    constructor
    · intro missing
      refine Classical.byContradiction fun h => ?_
      exact missing ((initial y (fun i hi eq => h ⟨i,hi,eq⟩)).mem z)
    rintro ⟨i,hi,rfl⟩
    rw [hi]
    exact ((hit i).front z).2

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.Live.mem
#print axioms MHDFourCusp.MHD.General.domain_of_envelope
