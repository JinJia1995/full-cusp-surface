import MHDFourCusp.TiltedContactBump

/-!
# Exact intersection with the boundary of one development

This step uses physical columns only below the contact time. Away
from the center the roof is strictly lower than that time. There is
no regularity assumption on the final horizontal face.
-/
set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8000
noncomputable section
namespace MHDFourCusp.Cauchy.CuspRoof
open Cusp Cartesian FullAtlas FullBoundary Set Filter Topology

def times (τ : Family → ℝ) (h : ℝ) (S : SurfaceData) : SurfaceData :=
  fun i y => τ i-h+S i y

variable {B : ℝ → ℝ} {h : ℝ} {w τ : Family → ℝ} {S X : SurfaceData}
  {P : FullBoundary.Problem 2 MHD.State} {u : Development P}

theorem at_center (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i)
    (inj : Function.Injective τ) (i : Family) (y : Y 2) :
    roof B h w S X (X i y) y = times τ h S i y := by
  have near : |X i y-X i y| < w i := by simpa using wide i
  rw [inside wide near (fun j => flat j _ y) inj,sub_self,zero_div,peak_zero,times]
  ring

/-- Within a single lift there is strict clearance away from the
center. The older open development suffices outside all four lifts. -/
theorem column (hh : 0 < h) (pos : ∀ i y, 0 < S i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i) (inj : Function.Injective τ)
    (old : ∀ x y t, 0 ≤ t → t < B x-h/2 → event t x y ∈ u.dom)
    (new : ∀ i x y, |x-X i y| < w i → ∀ t ∈ Ico 0 (times τ h S i y), event t x y ∈ u.dom)
    (x : ℝ) (y : Y 2) {t : ℝ} (ht : 0 ≤ t) (below : t ≤ roof B h w S X x y)
    (off : t = roof B h w S X x y → event t x y ∉ contacts (times τ h S) X) :
    event t x y ∈ u.dom := by
  by_cases near : ∃ i, |x-X i y| < w i
  · obtain ⟨i,hi⟩ := near
    apply new i x y hi t
    refine ⟨ht,?_⟩
    by_cases eq : x = X i y
    · subst x
      rcases lt_or_eq_of_le below with lt|touch
      · exact lt.trans_eq (at_center wide flat inj i y)
      exact False.elim (off touch (event_mem_iff.mpr
        ⟨i,touch.trans (at_center wide flat inj i y),rfl⟩))
    have small := mul_lt_mul_of_pos_left
      (peak_strict (div_ne_zero (sub_ne_zero.mpr eq) (wide i).ne')) (add_pos hh (pos i y))
    rw [inside wide hi (fun j => flat j x y) inj] at below
    unfold times
    linarith only [small,below]
  · have far (i) : w i ≤ |x-X i y| := le_of_not_gt fun hi => near ⟨i,hi⟩
    rw [away wide far] at below
    exact old x y t ht (by linarith only [below,hh])

theorem exact_face (hh : 0 < h) (base : ∀ x, 2*h < B x)
    (pos : ∀ i y, 0 < S i y) (wide : ∀ i, 0 < w i)
    (flat : ∀ i x y, |x-X i y| < w i → B x = τ i) (inj : Function.Injective τ)
    (old : ∀ x y t, 0 ≤ t → t < B x-h/2 → event t x y ∈ u.dom)
    (new : ∀ i x y, |x-X i y| < w i → ∀ t ∈ Ico 0 (times τ h S i y), event t x y ∈ u.dom)
    (impact : contacts (times τ h S) X ⊆ frontier u.dom \ u.dom) :
    let R := roof B h w S X
    under R ⊆ u.dom ∧ face R ∩ frontier u.dom = contacts (times τ h S) X ∧
      face R \ u.dom = contacts (times τ h S) X ∧
      (∀ i y, R (X i y) y = times τ h S i y) := by
  intro R
  have cols := column hh pos wide flat inj old new
  have arrive : contacts (times τ h S) X ⊆ face R := by
    rintro _ ⟨i,y,rfl⟩
    change time 2 (event _ _ _) = top R (event _ _ _)
    simp only [top,FullAtlas.time_event,FullAtlas.long_event,transverse_event,R,
      at_center wide flat inj]
  have onFace {p} (hp : p ∈ face R) : 0 < time 2 p := by
    rw [show time 2 p = top R p from hp]
    exact positive hh base pos _ _
  have covered {p} (hp : p ∈ face R) (no : p ∉ contacts (times τ h S) X) : p ∈ u.dom := by
    have on := cols (longitudinal 2 p) (transverse p) (onFace hp).le
      (le_of_eq hp) (fun _ => by rw [event_coordinates]; exact no)
    rwa [event_coordinates] at on
  refine ⟨?_,?_,?_,at_center wide flat inj⟩
  · intro p hp
    have on := cols (longitudinal 2 p) (transverse p) hp.1 hp.2.le
      (fun eq => (hp.2.ne eq).elim)
    rwa [event_coordinates] at on
  · ext p
    constructor
    · rintro ⟨face',fr⟩
      by_contra no
      exact fr.2 (mem_interior_iff_mem_nhds.mpr (u.nhds_of_pos (covered face' no) (onFace face')))
    · exact fun hit => ⟨arrive hit,(impact hit).1⟩
  · ext p
    constructor
    · rintro ⟨face',out⟩
      exact by_contra fun no => out (covered face' no)
    · exact fun hit => ⟨arrive hit,(impact hit).2⟩

end MHDFourCusp.Cauchy.CuspRoof
end
#print axioms MHDFourCusp.Cauchy.CuspRoof.exact_face
