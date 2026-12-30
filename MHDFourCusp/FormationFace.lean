import MHDFourCusp.FormationOpenSlice

/-!
# The exact contact set in the smaller maximal development

Closed-ball control on the incoming region extends by continuity
to each regular face point. Use the strict radius margin to place it
in the open state neighborhood. The frontier calculation uses
positive time, because time zero is itself a topological boundary.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8200
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHD (State rest)

variable {r c : ℝ} {g : Datum} {R : Height} {A : Set (Space 2)}
  {u : Development (problem MHD.Ω g)}
  {v : Development (problem (Metric.ball rest r) g)}

theorem vertical_face {z : Space 2} (hz : z ∈ face R) (adm : Admissible R) :
    Tendsto (vertical z) (𝓝[<] (time 2 z)) (𝓝 z) ∧
      ∀ᶠ s in 𝓝[<] (time 2 z), vertical z s ∈ under R := by
  have ht : time 2 z = top R z := hz
  have hp : 0 < time 2 z := (adm.positive _ _).trans_eq ht.symm
  refine ⟨by simpa only [vertical_self] using
    ((continuous_vertical z).tendsto (time 2 z)).mono_left (nhdsWithin_le_nhds (s := Iio _)),?_⟩
  filter_upwards [Ico_mem_nhdsLT hp] with s hs
  change 0 ≤ time 2 (vertical z s) ∧ time 2 (vertical z s) < top R (vertical z s)
  rw [time_vertical]
  exact ⟨hs.1,by simpa only [top,vertical,long_event,transverse_event] using hs.2.trans_eq ht⟩

theorem face_control (adm : Admissible R)
    (size : MapsTo u.sol (under R) (Metric.closedBall rest c))
    {z : Space 2} (hz : z ∈ face R) (inside : z ∈ u.dom) :
    u.sol z ∈ Metric.closedBall rest c := by
  have ht : 0 < time 2 z := (adm.positive _ _).trans_eq (show time 2 z = top R z from hz).symm
  obtain ⟨lim,mem⟩ := vertical_face hz adm
  have cont := (u.smooth z inside).continuousWithinAt.continuousAt (world_nhds ht)
  exact Metric.isClosed_closedBall.mem_of_tendsto (cont.tendsto.comp lim)
    (mem.mono fun _ h => size h)

theorem exact_frontier {P : Problem 2 State} {d : Development P} (adm : Admissible R)
    (live : under R ⊆ d.dom) : face R ∩ frontier d.dom = face R \ d.dom := by
  ext z
  constructor
  · rintro ⟨hz,hf⟩
    have ht : 0 < time 2 z := (adm.positive _ _).trans_eq (show time 2 z = top R z from hz).symm
    exact ⟨hz,fun hin => hf.2 (mem_interior_iff_mem_nhds.mpr (d.nhds_of_pos hin ht))⟩
  rintro ⟨hz,out⟩
  obtain ⟨lim,mem⟩ := vertical_face hz adm
  exact ⟨hz,mem_closure_of_tendsto lim (mem.mono fun _ h => live h),
    fun h => out (interior_subset h)⟩

theorem same_face (hr : c < r) (K : Neighborhood (Metric.ball rest r))
    (vg : Greatest v) (sub : v.dom ⊆ u.dom)
    (adm : Admissible R) (inside : under R ⊆ u.dom)
    (size : MapsTo u.sol (under R) (Metric.closedBall rest c))
    (hit : face R \ u.dom = A) :
    under R ⊆ v.dom ∧ face R ∩ frontier v.dom = A ∧ face R \ v.dom = A := by
  have lower := Metric.closedBall_subset_ball hr (x := rest)
  have safe : MapsTo u.sol (under R) (Metric.ball rest r) := fun _ hz => lower (size hz)
  have alive := safe_subgraph K v vg adm inside safe
  have live := regular_survives K v vg adm (fun _ hz => ⟨inside hz,safe hz⟩)
  have eq : face R \ v.dom = A := by
    rw [← hit]
    ext z
    constructor
    · rintro ⟨hz,missing⟩
      have stamp : time 2 z = top R z := hz
      have ht : 0 ≤ time 2 z := ((adm.positive _ _).trans_eq stamp.symm).le
      exact ⟨hz,fun hin => missing (live z ht stamp.le hin (lower (face_control adm size hz hin)))⟩
    exact fun h => ⟨h.1,fun hh => h.2 (sub hh)⟩
  exact ⟨alive,(exact_frontier adm alive).trans eq,eq⟩

end MHDFourCusp.Cauchy
end
#print axioms MHDFourCusp.Cauchy.same_face
