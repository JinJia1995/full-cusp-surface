import MHDFourCusp.FormationFace

/-!
# Exact first slice in the prescribed open state ball

Shrinking the state set can in general shorten a development. Here
the slab controls all regular endpoints with a strict margin, so the
entire closed first slice has identical membership. At no point is
inclusion in the larger maximal domain used in the reverse direction.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8500
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open MHD (State rest)

variable {r c t : ℝ} {g : Datum} {R : Height} {T X : SurfaceData}
  {u : Development (problem MHD.Ω g)}
  {v : Development (problem (Metric.ball rest r) g)}

theorem same_first (hr : c < r) (K : Neighborhood (Metric.ball rest r))
    (vg : Greatest v) (sub : v.dom ⊆ u.dom)
    (ht : 0 < t) (first : Joined.Minimum T t)
    (big : IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ time 2 p → time 2 p < b → p ∈ u.dom} t)
    (hits : ∀ x y, event t x y ∉ u.dom ↔ ∃ i, t = T i y ∧ x = X i y)
    (values : ∀ z, 0 ≤ time 2 z → time 2 z ≤ t → z ∉ contacts T X →
      z ∈ u.dom ∧ u.sol z ∈ Metric.closedBall rest c) :
    IsGreatest {b : ℝ | 0 ≤ b ∧ ∀ p, 0 ≤ time 2 p → time 2 p < b → p ∈ v.dom} t ∧
    (∀ z, 0 ≤ time 2 z → time 2 z ≤ t → (z ∈ v.dom ↔ z ∈ u.dom)) ∧
    (∀ x y, (event t x y ∉ v.dom ↔ ∃ i, t = T i y ∧ x = X i y) ∧
      (event t x y ∉ v.dom → event t x y ∈ frontier v.dom)) := by
  have safe (z) (hz : 0 ≤ time 2 z) (late : time 2 z ≤ t) (inside : z ∈ u.dom) :
      u.sol z ∈ Metric.ball rest r := by
    refine Metric.closedBall_subset_ball hr (values z hz late ?_).2
    rintro ⟨i,y,rfl⟩
    rw [time_event] at late
    have same := (first.1 i y).antisymm late
    exact (hits (X i y) y).mpr ⟨i,same,rfl⟩ (by rwa [same])
  have before (p) (hp : 0 ≤ time 2 p) (early : time 2 p < t) :=
    And.intro (big.1.2 p hp early) (safe p hp early.le (big.1.2 p hp early))
  have live := first_survives K v vg ht before
  have eq (p) (hp : 0 ≤ time 2 p) (early : time 2 p ≤ t) : p ∈ v.dom ↔ p ∈ u.dom :=
    ⟨fun h => sub h,fun h => live p hp early h (safe p hp early h)⟩
  have short (p) (hp : 0 ≤ time 2 p) (early : time 2 p < t) : p ∈ v.dom :=
    (eq p hp early.le).mpr (big.1.2 p hp early)
  refine ⟨⟨⟨ht.le,short⟩,fun b hb => big.2 ⟨hb.1,fun p hp e => sub (hb.2 p hp e)⟩⟩,eq,?_⟩
  intro x y
  have stamp := time_event t x y
  refine ⟨(not_congr (eq _ (ht.le.trans_eq stamp.symm) stamp.le)).trans (hits x y),?_⟩
  intro missing
  have face : event t x y ∈ Cauchy.face (fun _ _ => t) := stamp
  have edge := exact_frontier (d := v) (Admissible.flat ht) (fun p hp => short p hp.1 hp.2)
  exact (show event t x y ∈ Cauchy.face (fun _ _ => t) ∩ frontier v.dom from
    edge.symm ▸ (show event t x y ∈ Cauchy.face (fun _ _ => t) \ v.dom from ⟨face,missing⟩)).2

theorem same_domain (hr : c < r) (K : Neighborhood (Metric.ball rest r))
    (ug : Greatest u) (adm : Admissible R) (inside : under R ⊆ u.dom)
    (size : MapsTo u.sol (under R) (Metric.closedBall rest c))
    (hit : face R \ u.dom = contacts T X) :
    ∃ v : Development (problem (Metric.ball rest r) g),
      Greatest v ∧ v.dom = unionDom (problem (Metric.ball rest r) g) ∧
      v.sol = u.sol ∧ v.dom ⊆ u.dom ∧ under R ⊆ v.dom ∧
      face R ∩ frontier v.dom = contacts T X ∧ face R \ v.dom = contacts T X ∧
      ∀ H, Admissible H → under H ⊆ u.dom →
        MapsTo u.sol (under H) (Metric.closedBall rest c) → under H ⊆ v.dom := by
  have sub := Metric.closedBall_subset_ball hr (x := rest)
  obtain ⟨v,vg,union,sol,less,_⟩ := same_field K ug adm inside (fun _ hz => sub (size hz))
  obtain ⟨lower,front,missing⟩ := same_face hr K vg less adm inside size hit
  exact ⟨v,vg,union,sol,less,lower,front,missing,fun _ ad live val =>
    safe_subgraph K v vg ad live (fun _ hz => sub (val hz))⟩

end MHDFourCusp.Cauchy
end
#print axioms MHDFourCusp.Cauchy.same_first
#print axioms MHDFourCusp.Cauchy.same_domain
