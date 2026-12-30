import MHDFourCusp.Contact

/-!
# Four surfaces in a single development

The upper graph may depend on the longitudinal position. The comparison
argument is valid even when the incoming charts and the regular restarts
are realized in different developments of the same datum.
-/

set_option autoImplicit false
namespace MHDFourCusp.Cauchy
open Cusp Cusp.Cartesian Cusp.FullAtlas Cusp.FullBoundary
open Set
noncomputable section

abbrev Height := ℝ → Y 2 → ℝ
abbrev SurfaceData := Family → Y 2 → ℝ

def top (R : Height) (p : Space 2) := R (longitudinal 2 p) (transverse p)

def under (R : Height) : Set (Space 2) := {p | 0 ≤ time 2 p ∧ time 2 p < top R p}
def face (R : Height) : Set (Space 2) := {p | time 2 p = top R p}

def contacts (T X : SurfaceData) : Set (Space 2) :=
  {p | ∃ i y, p = event (T i y) (X i y) y}

theorem event_mem_iff {t x : ℝ} {y : Y 2} {T X : SurfaceData} :
    event t x y ∈ contacts T X ↔ ∃ i, t = T i y ∧ x = X i y := by
  constructor
  · rintro ⟨i,z,h⟩
    have hz := congrArg (@transverse 2) h
    simp only [transverse_event] at hz
    subst z
    exact ⟨i, by simpa using congrArg (time 2) h, by simpa using congrArg (longitudinal 2) h⟩
  · rintro ⟨i,rfl,rfl⟩
    exact ⟨i,y,rfl⟩

variable {P : FullBoundary.Problem 2 MHD.State} {R : Height} {T X : SurfaceData}

/-- The strict region is covered from the initial slice. The local
extension test is required only at regular points of the graph. -/
structure Joined (P : FullBoundary.Problem 2 MHD.State) (R : Height) (T X : SurfaceData) :
    Prop where
  positive : ∀ x y, 0 < R x y
  cover : ∀ p ∈ under R, ∃ f : Development P, p ∈ f.dom
  height : ∀ i y, R (X i y) y = T i y
  pinch : ∀ i y, Nonempty (Pinch P (T i y) (X i y) y)
  restart : ∀ x y, (∀ i, R x y = T i y → x ≠ X i y) →
    ∃ f : Development P, event (R x y) x y ∈ f.dom

namespace Joined
variable (J : Joined P R T X) (d : Development P) (hd : Greatest d)

include J hd

theorem covered : under R ⊆ d.dom := by
  intro p hp
  obtain ⟨f,hf⟩ := J.cover p hp
  exact (hd f).1 hf

theorem excluded : ∀ p ∈ contacts T X, p ∈ frontier d.dom ∧ p ∉ d.dom := by
  rintro _ ⟨i,y,rfl⟩
  obtain ⟨c⟩ := J.pinch i y
  exact c.on_boundary d hd

theorem continued {p : Space 2} (hp : p ∈ face R) (notHit : p ∉ contacts T X) :
    p ∈ d.dom := by
  have eq : event (R (longitudinal 2 p) (transverse p)) (longitudinal 2 p) (transverse p) = p := by
    rw [← show time 2 p = R (longitudinal 2 p) (transverse p) from hp, event_coordinates]
  obtain ⟨f,hf⟩ := J.restart (longitudinal 2 p) (transverse p) (by
    intro i ht hx
    apply notHit
    exact ⟨i, transverse p, by rw [← ht, ← hx, eq]⟩)
  rw [eq] at hf
  exact (hd f).1 hf

theorem boundary : face R ∩ frontier d.dom = contacts T X := by
  ext p
  constructor
  · rintro ⟨hp,hf⟩
    by_contra hn
    have ht : 0 < time 2 p := by rw [show time 2 p = top R p from hp]; exact J.positive _ _
    exact hf.2 (mem_interior_iff_mem_nhds.mpr
      (d.nhds_of_pos (J.continued d hd hp hn) ht))
  · intro h
    refine ⟨?_, (J.excluded d hd p h).1⟩
    obtain ⟨i,y,rfl⟩ := h
    simp [face, top, J.height]

/-- A delayed minimum can leave part of the first slice above the graph.
Only these columns require one additional regular development. -/
def Extra (P : FullBoundary.Problem 2 MHD.State) (R : Height) (t : ℝ) : Prop :=
  ∀ x y, R x y < t → ∃ f : Development P, event t x y ∈ f.dom

def Minimum (T : SurfaceData) (t : ℝ) : Prop :=
  (∀ i y, t ≤ T i y) ∧ ∃ i y, t = T i y

variable {t : ℝ}

theorem through {p : Space 2} (extra : Extra P R t)
    (h₀ : 0 ≤ time 2 p) (ht : time 2 p ≤ t) (notHit : p ∉ contacts T X) :
    p ∈ d.dom := by
  rcases lt_trichotomy (time 2 p) (top R p) with lt|eq|gt
  · exact J.covered d hd ⟨h₀,lt⟩
  · exact J.continued d hd eq notHit
  obtain ⟨f,hf⟩ := extra _ _ (gt.trans_le ht)
  have hmem : vertical p t ∈ d.dom := (hd f).1 hf
  have back := d.segment _ hmem (show time 2 p ∈ Icc 0 (time 2 (vertical p t)) by
    rw [time_vertical]
    exact ⟨h₀,ht⟩)
  simpa only [vertical, long_event, transverse_event, event_coordinates] using back

theorem first_slice (hmin : Minimum T t) (extra : Extra P R t) (x : ℝ) (y : Y 2) :
    event t x y ∉ d.dom ↔ ∃ i, t = T i y ∧ x = X i y := by
  rw [← event_mem_iff]
  constructor
  · intro hn
    by_contra hh
    obtain ⟨j,z,rfl⟩ := hmin.2
    obtain ⟨c⟩ := J.pinch j z
    exact hn (J.through d hd extra (by rw [time_event]; exact c.positive.le)
      (by rw [time_event]) hh)
  · exact fun h => (J.excluded d hd _ h).2

/-- The supremum is attained for half-open time slabs. -/
theorem slab_time (hmin : Minimum T t) (extra : Extra P R t) :
    IsGreatest {s : ℝ | 0 ≤ s ∧ ∀ p, 0 ≤ time 2 p → time 2 p < s → p ∈ d.dom} t := by
  obtain ⟨hl,i,y,rfl⟩ := hmin
  obtain ⟨c⟩ := J.pinch i y
  refine ⟨⟨c.positive.le, ?_⟩, ?_⟩
  · intro p h₀ ht
    apply J.through d hd extra h₀ ht.le
    rintro ⟨j,z,rfl⟩
    rw [time_event] at ht
    exact not_lt_of_ge (hl j z) ht
  · intro s hs
    apply le_of_not_gt
    intro h
    exact (c.on_boundary d hd).2 (hs.2 _ (by rw [time_event]; exact c.positive.le)
      (by rw [time_event]; exact h))

end Joined

theorem joined_maximal {W : Set MHD.State} {g : Datum}
    (hw : IsOpen W) (hp : W ⊆ MHD.Ω) (J : Joined (problem W g) R T X) :
    ∃ d : Development (problem W g), Greatest d ∧ d.dom = unionDom (problem W g) ∧
      under R ⊆ d.dom ∧ face R ∩ frontier d.dom = contacts T X := by
  have h0 : event 0 0 (0 : Y 2) ∈ under R := by
    simp only [under, top, mem_setOf_eq, time_event, long_event, transverse_event]
    exact ⟨le_rfl, J.positive _ _⟩
  obtain ⟨d₀,_⟩ := J.cover _ h0
  obtain ⟨d,hd,eq,_⟩ := maximal hw hp d₀
  exact ⟨d,hd,eq,J.covered d hd,J.boundary d hd⟩

end
end MHDFourCusp.Cauchy
