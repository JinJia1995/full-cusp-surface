import MHDFourCusp.BelowContacts
import MHDFourCusp.PlaneTops
import MHDFourCusp.LowerGraph

/-!
# The whole first slice and the regular portion of the upper face

For one point away from a singular position, lower the relevant flat
graph only near its center. At the chosen point the lowered graph keeps
its original height. A uniform spacing bound below this graph now gives
a development of a neighborhood of that point.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open MHD PlaneRays PlaneFlow Set Filter Topology Family
open scoped ContDiff

variable {ε η D r B : ℝ} {C t a x : Family → ℝ}
  {T H : ℝ → ℝ} {U : PlaneRays.Profile} {K : Set State}
  {d : Development (planeProblem ε)} {s z : ℝ}

def SmoothAt (d : Development (planeProblem ε)) (p : Space 2) : Prop :=
  p ∈ d.dom ∧ (0 < time 2 p → ContDiffAt ℝ ∞ d.sol p)

theorem Reach.smooth (h : Reach ε H) (c : Control ε K B) (hp : ∀ y, H y < horizon/ε)
    (hd : Greatest d) (hs : 0 ≤ s) (hz : s ≤ H z) (y : Y 2) :
    SmoothAt d (event s z y) := by
  obtain ⟨S,V,v,hcap,hi⟩ := h.cap (div_pos horizon_pos c.pos) hp
  have safe (q) (hq : Below S q) := c.safe ((c.estimate _ _ v hcap).bg.states q hq)
  let f := v.development safe
  have hb : Below S (s,z) := ⟨hs,hz.trans_lt (hi z)⟩
  have hl : event s z y ∈ f.dom := by
    change Below S (planeProj (event s z y))
    rwa [planeProj_event]
  refine ⟨(hd f).1 hl,?_⟩
  intro hpos
  have he : d.sol =ᶠ[𝓝 (event s z y)] planeLift V :=
    eventually_of_mem (f.nhds_of_pos hl hpos) fun _ hq => (hd f).2 hq
  have hc : ContDiffAt ℝ ∞ V (planeProj (event s z y)) := by
    rw [planeProj_event]
    exact (v.smooth _ hb).self_of_nhds
  exact (hc.comp _ planeProj.contDiff.contDiffAt).congr_of_eventuallyEq he

structure Ready (ε η D r : ℝ) (C : Family → ℝ) (T : ℝ → ℝ)
    (U : PlaneRays.Profile) (t a x : Family → ℝ) : Prop where
  formation : PlaneFormation ε η D r C T U t a x
  small : r ≤ 1
  tops : PlaneTops ε T U t x
  separated : Nondegenerate U t x
  initial : Reach ε (fun _ => 1)
  control : ∃ K B, Control ε K B

namespace Ready
variable (h : Ready ε η D r C T U t a x)
include h

theorem smooth (hd : Greatest d) (hf : ContDiff ℝ ∞ H) (hs : Slope H) (hp : ∀ y, 0 < H y)
    (ht : ∃ b D, ∀ y, D ≤ |y| → H y = b)
    (hu : ∀ y, H y ≤ max (T y) (t rightFast)) (hx : ∀ i, H (x i) < t i)
    (h₀ : 0 ≤ s) (hz : s ≤ H z) (y : Y 2) : SmoothAt d (event s z y) := by
  obtain ⟨_,_,c⟩ := h.control
  have hr := h.formation.reach h.small c h.initial h.tops.before h.separated hf hs hp ht hu hx
  have hm : t rightFast < horizon/ε :=
    (h.tops.contact rightFast).symm.trans_lt (h.tops.horizon_bound _)
  exact hr.smooth c (fun v => (hu v).trans_lt (max_lt (h.tops.horizon_bound v) hm)) hd h₀ hz y

theorem first_positive : 0 < t rightFast :=
  (div_pos PlaneEndpoint.gap_pos h.formation.endpoints.separation.positive).trans
    (h.formation.endpoints.separation.start _)

theorem slab (hd : Greatest d) (h₀ : 0 ≤ s) (ht : s < t rightFast) (z : ℝ) (y : Y 2) :
    SmoothAt d (event s z y) := by
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  apply h.smooth (H := fun _ => b) hd contDiff_const _ (fun _ => h₀.trans_lt hb)
    ⟨b,0,fun _ _ => rfl⟩ (fun _ => hb'.le.trans (le_max_right _ _)) _ h₀ hb.le y
  · intro x y
    rw [sub_self]
    positivity
  · intro i
    by_cases he : i = rightFast
    · rwa [he]
    exact hb'.trans (h.formation.endpoints.separation.first he)

theorem first_other (hd : Greatest d) (hz : z ≠ x rightFast) (y : Y 2) :
    SmoothAt d (event (t rightFast) z y) := by
  have slope : Slope (fun _ => t rightFast) := by
    intro x y
    rw [sub_self]
    positivity
  obtain ⟨F,g⟩ := lower_graph contDiff_const (fun _ => h.first_positive) slope
    ⟨0,fun _ _ => rfl⟩ (Eventually.of_forall fun _ => rfl) hz
  apply h.smooth (H := F) hd g.smooth g.slope g.positive ⟨_,g.tail⟩
    (fun y => (g.below y).trans (le_max_right _ _)) _ h.first_positive.le g.fixed.ge y
  intro i
  by_cases he : i = rightFast
  · rw [he]; exact g.strict
  exact (g.below _).trans_lt (h.formation.endpoints.separation.first he)

theorem face_other (hd : Greatest d) (hz : ∀ i, z ≠ x i) (y : Y 2) :
    SmoothAt d (event (T z) z y) := by
  obtain ⟨S,f⟩ := h.tops.family
  obtain ⟨i,hi⟩ := f.cover z
  obtain ⟨F,g⟩ := lower_graph (f.smooth i) (f.positive i) (f.slope i)
    (f.tail i) (f.flat i) (hz i)
  apply h.smooth (H := F) hd g.smooth g.slope g.positive ⟨_,g.tail⟩
    (fun y => (g.below y).trans ((f.below i y).trans (le_max_left _ _))) _
    (h.tops.positive _).le (g.fixed.trans hi).ge y
  intro j
  by_cases hj : j = i
  · rw [hj]; exact g.strict.trans_eq (f.contact i)
  exact (g.below _).trans_lt (f.foreign i j hj)

theorem first_iff (hd : Greatest d) (z : ℝ) (y : Y 2) :
    event (t rightFast) z y ∉ d.dom ↔ z = x rightFast := by
  refine ⟨fun hn => Classical.byContradiction fun hz => hn (h.first_other hd hz y).1,?_⟩
  rintro rfl
  exact h.formation.regular.excluded h.formation.safe
    (h.formation.hit _).singular (h.formation.incoming h.small rightFast) d y

theorem face_iff (hd : Greatest d) (z : ℝ) (y : Y 2) :
    event (T z) z y ∉ d.dom ↔ ∃ i, z = x i := by
  constructor
  · intro hn
    by_contra he
    exact hn (h.face_other hd (fun i hi => he ⟨i,hi⟩) y).1
  · rintro ⟨i,rfl⟩
    rw [h.tops.contact i]
    exact h.formation.regular.excluded h.formation.safe
      (h.formation.hit i).singular (h.formation.incoming h.small i) d y

theorem whole (hd : Greatest d) :
    IsGreatest {s : ℝ | 0 ≤ s ∧ ∀ p, 0 ≤ time 2 p → time 2 p < s → p ∈ d.dom} (t rightFast) := by
  refine ⟨⟨h.first_positive.le,?_⟩,?_⟩
  · intro p h₀ ht
    simpa only [event_coordinates] using
      (h.slab hd h₀ ht (longitudinal 2 p) (transverse p)).1
  · intro s hs
    by_contra! ht
    exact ((h.first_iff hd _ 0).mpr rfl) (hs.2 _
      (by rw [time_event]; exact h.first_positive.le)
      (by rw [time_event]; exact ht))

end Ready

theorem ready (hη : 0 < η) :
    ∃ (D r : ℝ) (C : Family → ℝ), 0 < D ∧ 0 < r ∧ r ≤ 1 ∧ (∀ i, 0 < C i) ∧
      ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ T U t a x, Ready ε η D r C T U t a x := by
  obtain ⟨D,r,C,hD,hr,hr',hC,h⟩ := plane_formation_tops hη
  obtain ⟨K,B,hb⟩ := controlled
  refine ⟨D,r,C,hD,hr,hr',hC,?_⟩
  filter_upwards [h,nondegenerate hD.le hη hr hr' C,start,hb] with ε he hl h₀ hctrl
  obtain ⟨T,U,t,a,x,hf,ht⟩ := he
  exact ⟨T,U,t,a,x,hf,hr',ht,hl T U t a x hf,h₀,K,B,hctrl⟩

end MHDFourCusp.Regional
end
