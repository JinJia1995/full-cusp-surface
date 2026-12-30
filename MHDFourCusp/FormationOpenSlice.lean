import MHDFourCusp.FormationDomain
import MHDFourCusp.PlaneInvariant
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Regular endpoint points survive restriction to the smaller state set

The new height over an admissible graph is the old height plus
1/256 of the distance from the face point to the complement of
the regular open set. The graph has slope at most 145/256, still
strictly below 4/7. No uniform restart time is needed. Both the
horizontal first slice and the bent physical roof are covered.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.Cauchy
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology
open Regional.PlaneInvariant (vertical_eq vertical_add)
open MHD (State)

variable {W : Set State} {g : Datum} {t : ℝ} {u : Development (problem MHD.Ω g)}

def regularOpen (W : Set State) (u : Development (problem MHD.Ω g)) : Set (Space 2) :=
  {p | 0 < time 2 p ∧ p ∈ u.dom ∧ u.sol p ∈ W}

theorem isOpen_regular (K : Neighborhood W) (u : Development (problem MHD.Ω g)) :
    IsOpen (regularOpen W u) := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨ht,hp,hw⟩
  have cont := (u.smooth p hp).continuousWithinAt.continuousAt (world_nhds ht)
  exact Filter.inter_mem ((time 2).continuous.continuousAt (lt_mem_nhds ht))
    (Filter.inter_mem (u.nhds_of_pos hp ht) (cont (K.openSet.mem_nhds hw)))

theorem regular_shift (i : Fin 2) (p : Space 2) :
    shift i p ∈ regularOpen W u ↔ p ∈ regularOpen W u := by
  have per : shift i p ∈ u.dom ↔ p ∈ u.dom := u.periodic i p
  by_cases h : p ∈ u.dom
  · have eq : u.sol (shift i p) = u.sol p := u.shift i p h
    simp only [regularOpen,mem_setOf_eq,shift_time,per,eq]
  simp only [regularOpen,mem_setOf_eq,per,h,false_and,and_false]

theorem regular_complement (i : Fin 2) :
    shift i '' (regularOpen W u)ᶜ = (regularOpen W u)ᶜ := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact fun hp => hq ((regular_shift _ _).mp hp)
  intro hp
  let q := p - (2*Real.pi) • e (some i.succ)
  have eq : shift i q = p := sub_add_cancel p _
  exact ⟨q,fun hq => hp (eq ▸ (regular_shift _ _).mpr hq),eq⟩

variable {R : Height}

private theorem vertical_contraction (adm : Admissible R) (p q : Space 2) :
    dist (vertical p (top R p)) (vertical q (top R q)) ≤ dist p q := by
  refine (dist_pi_le_iff dist_nonneg).mpr ?_
  rintro (_|i)
  · change dist (time 2 (vertical p (top R p))) (time 2 (vertical q (top R q))) ≤ _
    rw [time_vertical,time_vertical,Real.dist_eq]
    have l := adm.slope q p
    rw [dist_comm q p] at l
    have r := adm.slope p q
    have hd := dist_nonneg (x := p) (y := q)
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [r,l,hd]
  simpa [vertical_eq,e] using dist_le_pi_dist p q (some i)

private theorem vertical_width (p : Space 2) (t : ℝ) (ht : t ≤ time 2 p) :
    dist (vertical p t) p ≤ time 2 p-t := by
  refine (dist_pi_le_iff (sub_nonneg.mpr ht)).mpr ?_
  rintro (_|i)
  · change dist (time 2 (vertical p t)) (time 2 p) ≤ _
    rw [time_vertical,Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ht)]
  simpa [vertical_eq,e] using sub_nonneg.mpr ht

def openHeight (W : Set State) (u : Development (problem MHD.Ω g)) (R : Height) : Height :=
  fun x y => R x y + Metric.infDist (event (R x y) x y) (regularOpen W u)ᶜ / 256

theorem openHeight_properties (adm : Admissible R) :
    let H := openHeight W u R
    (∀ x y, 0 < H x y) ∧ (∀ i p, top H (shift i p) = top H p) ∧
    ∀ p q, top H p-top H q ≤ 145/256*dist p q := by
  intro H
  refine ⟨fun x y => add_pos_of_pos_of_nonneg (adm.positive x y)
    (div_nonneg Metric.infDist_nonneg (by norm_num)),?_,?_⟩
  · intro i p
    have iso : Isometry (shift i) := isometry_add_right _
    have stamp : vertical (shift i p) (top R p) = shift i (vertical p (top R p)) :=
      vertical_add (by simp [Cartesian.time,e]) p _
    have eq := Metric.infDist_image (x := vertical p (top R p)) (t := (regularOpen W u)ᶜ) iso
    rw [regular_complement] at eq
    change top R (shift i p)+Metric.infDist (vertical (shift i p) (top R (shift i p)))
      (regularOpen W u)ᶜ/256 =
      top R p+Metric.infDist (vertical p (top R p)) (regularOpen W u)ᶜ/256
    rw [adm.periodic,stamp,eq]
  intro p q
  let B := (regularOpen W u)ᶜ
  change top R p+Metric.infDist (vertical p (top R p)) B/256-
    (top R q+Metric.infDist (vertical q (top R q)) B/256) ≤ _
  have price : Metric.infDist (vertical p (top R p)) B ≤
      Metric.infDist (vertical q (top R q)) B +
      dist (vertical p (top R p)) (vertical q (top R q)) := Metric.infDist_le_infDist_add_dist
  linarith only [price,vertical_contraction adm p q,adm.slope p q]

theorem openHeight_regular
    (slab : ∀ p ∈ under R, p ∈ u.dom ∧ u.sol p ∈ W) :
    ∀ p ∈ under (openHeight W u R), p ∈ u.dom ∧ u.sol p ∈ W := by
  intro p hp
  rcases lt_or_ge (time 2 p) (top R p) with early|late
  · exact slab _ ⟨hp.1,early⟩
  have h : time 2 p < top R p +
      Metric.infDist (vertical p (top R p)) (regularOpen W u)ᶜ/256 := hp.2
  have near : dist (vertical p (top R p)) p <
      Metric.infDist (vertical p (top R p)) (regularOpen W u)ᶜ :=
    by linarith only [h,late,vertical_width p _ late]
  have good : p ∈ regularOpen W u := not_not.mp (Metric.not_mem_of_dist_lt_infDist near)
  exact good.2

theorem openHeight_inside (K : Neighborhood W) (v : Development (problem W g)) (great : Greatest v)
    (adm : Admissible R) (slab : ∀ p ∈ under R, p ∈ u.dom ∧ u.sol p ∈ W) :
    under (openHeight W u R) ⊆ v.dom := by
  let H := openHeight W u R
  obtain ⟨pos,per,price⟩ := openHeight_properties (W := W) (u := u) adm
  have good := openHeight_regular slab
  have continuous : Continuous (top H) := by
    apply LipschitzWith.continuous (K := 145/256)
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro p q
    rw [Real.dist_eq]
    norm_num
    exact abs_sub_le_iff.mpr ⟨price p q,(dist_comm q p) ▸ price q p⟩
  let piece : Development (problem W g) := {
    dom := under H
    sol := u.sol
    nonneg := fun _ hz => hz.1
    relative := by
      have eq : downstairs (under H) = {p | time 2 p < top H p} := by
        ext p
        exact ⟨fun h => h.elim (fun hn => lt_trans hn (pos _ _)) And.right,
          fun ht => (lt_or_ge (time 2 p) 0).imp_right (fun hs => ⟨hs,ht⟩)⟩
      rw [eq]
      exact isOpen_lt (time 2).continuous continuous
    initial := fun _ ht => ⟨ht.ge,ht.trans_lt (pos _ _)⟩
    segment := by
      intro z hz s hs
      simp only [under,mem_setOf_eq,top,vertical,time_event,long_event,transverse_event]
      exact ⟨hs.1,hs.2.trans_lt hz.2⟩
    periodic := by
      intro i z
      change shift i z ∈ under H ↔ _
      simp only [under,mem_setOf_eq,shift_time,show top H (shift i z) = top H z from per i z]
    shift := fun i z hz => u.shift i z (good z hz).1
    safe := fun z hz => (good z hz).2
    trace := u.trace
    smooth := fun z hz => u.smooth z (good z hz).1
    solves := fun z hz => u.solves z (good z hz).1
    complete := complete_below_graph (top H) (by norm_num : (0:ℝ) < 7/4)
      (by norm_num : (0:ℝ) ≤ 145/256) (by norm_num) price
      (fun z h₀ ht => K.speed g _ (good z ⟨h₀,ht⟩).2) }
  exact (great piece).1

theorem regular_survives (K : Neighborhood W) (v : Development (problem W g)) (great : Greatest v)
    (adm : Admissible R) (slab : ∀ p ∈ under R, p ∈ u.dom ∧ u.sol p ∈ W) :
    ∀ p, 0 ≤ time 2 p → time 2 p ≤ top R p → p ∈ u.dom → u.sol p ∈ W → p ∈ v.dom := by
  have incl := openHeight_inside K v great adm slab
  intro p hp early mem safe
  refine incl ⟨hp,?_⟩
  change time 2 p < top R p + Metric.infDist (vertical p (top R p)) (regularOpen W u)ᶜ/256
  rcases early.eq_or_lt with eq|lt
  · have nonempty : ((regularOpen W u)ᶜ).Nonempty :=
      ⟨0,fun h => by simpa only [map_zero,lt_self_iff_false] using h.1⟩
    have here : p ∈ regularOpen W u := ⟨(adm.positive _ _).trans_eq eq.symm,mem,safe⟩
    have dist := ((isOpen_regular K u).isClosed_compl.not_mem_iff_infDist_pos nonempty).mp
      (show p ∉ (regularOpen W u)ᶜ from not_not.mpr here)
    rw [← eq,vertical_self]
    exact lt_add_of_pos_right _ (div_pos dist (by norm_num))
  exact lt.trans_le (le_add_of_nonneg_right (div_nonneg Metric.infDist_nonneg (by norm_num)))

theorem first_survives (K : Neighborhood W) (v : Development (problem W g)) (great : Greatest v)
    (ht : 0 < t)
    (slab : ∀ p, 0 ≤ time 2 p → time 2 p < t → p ∈ u.dom ∧ u.sol p ∈ W) :
    ∀ p, 0 ≤ time 2 p → time 2 p ≤ t → p ∈ u.dom → u.sol p ∈ W → p ∈ v.dom :=
  regular_survives K v great (Admissible.flat ht) (fun p hp => slab p hp.1 hp.2)

end MHDFourCusp.Cauchy
end
#print axioms MHDFourCusp.Cauchy.regular_survives
#print axioms MHDFourCusp.Cauchy.first_survives
