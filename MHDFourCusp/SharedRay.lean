import MHDFourCusp.RaisedRays
import MHDFourCusp.GraphPaste

/-!
# A characteristic shared by two plane developments

Follow the first ray and ask when it lies below the second graph.
At such a time, uniqueness on the common backward cone identifies the
inverse labels. The second ray then has precisely the same position.
Consequently the coincidence set is open by the strict graph inequality
and closed by continuity of both rays. It contains time zero.
-/

set_option autoImplicit false
noncomputable section
namespace MHDFourCusp.Regional
open Set Filter Topology MHD
open PlaneFlow (Below)
open PlaneRays (X α Background)

namespace Attained

variable {T S : ℝ → ℝ} {U V : PlaneRays.Profile} {K K' : Set State}
  {t a s ε : ℝ} {i : Family}

/-- When the endpoint of the first ray is also in the second region,
its inverse label determines the second forward position. -/
theorem position_of_below (h : Attained T U i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (initial : ∀ x, U (0,x) = V (0,x)) (hb : Below S (t,X U i (t,a))) :
    X U i (t,a) = X V i (t,a) := by
  have hi := (bg.label_eq bg' h.below hb initial i).symm.trans h.inverse
  have he : X V i (t,α V i (t,X U i (t,a))) = X U i (t,a) := (bg'.velocity i).at_end hb
  rw [hi] at he
  exact he.symm

private theorem zero_position (h : Attained T U i 0 a) : X U i (0,a) = a := by
  obtain ⟨_,_,ha,hx⟩ := h.travel
  exact hx.symm.trans ha

private theorem continuous_ray (h : Attained T U i t a) (bg : Background T U 1 K) :
    Continuous (fun u : Icc 0 t => X U i (u.val,a)) := by
  have hc : ContinuousOn (fun s => X U i (s,a)) (Icc 0 t) :=
    fun _ hs => (h.restrict bg hs).travel.ode.continuousAt.continuousWithinAt
  exact hc.restrict

theorem same_position (h : Attained T U i t a) (k : Attained S V i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (initial : ∀ x, U (0,x) = V (0,x)) : X U i (t,a) = X V i (t,a) := by
  let E := {s : Icc 0 t | X U i (s.val,a) = X V i (s.val,a)}
  have closed : IsClosed E := isClosed_eq (h.continuous_ray bg) (k.continuous_ray bg')
  have eq : E = {s : Icc 0 t | s.val < S (X U i (s.val,a))} := by
    ext s
    change X U i (s.val,a) = X V i (s.val,a) ↔ s.val < S (X U i (s.val,a))
    constructor
    · intro he
      rw [he]
      exact (k.restrict bg' s.property).below.2
    · intro hs
      exact (h.restrict bg s.property).position_of_below bg bg' initial ⟨s.property.1,hs⟩
  have opened : IsOpen E := by
    rw [eq]
    exact isOpen_lt continuous_subtype_val ((slope_continuous bg'.slope).comp (h.continuous_ray bg))
  have h₀ : 0 ∈ Icc (0:ℝ) t := left_mem_Icc.mpr h.below.1
  have nonempty : E.Nonempty := ⟨⟨0,h₀⟩,(h.restrict bg h₀).zero_position.trans
    (k.restrict bg' h₀).zero_position.symm⟩
  letI : PreconnectedSpace (Icc (0:ℝ) t) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have all : E = univ := (show IsClopen E from ⟨closed,opened⟩).eq_univ nonempty
  have ht : (⟨t,right_mem_Icc.mpr h.below.1⟩ : Icc 0 t) ∈ E := all.symm ▸ mem_univ _
  exact ht

theorem same_chart (h : Attained T U i t a) (k : Attained S V i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (initial : ∀ x, U (0,x) = V (0,x)) (ht : 0 < t) :
    X U i =ᶠ[𝓝 (t,a)] X V i := by
  have hb : Below S (t,X U i (t,a)) := by
    rw [h.same_position k bg bg' initial]
    exact k.below
  have hg := bg.chart_germ bg' h.below hb ht initial i
  rw [h.inverse] at hg
  exact hg

theorem same_spacing (h : Attained T U i t a) (k : Attained S V i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (initial : ∀ x, U (0,x) = V (0,x)) (ht : 0 < t) :
    Interaction.spacing (X U i) (t,a) = Interaction.spacing (X V i) (t,a) := by
  unfold Interaction.spacing
  rw [(h.same_chart k bg bg' initial ht).fderiv_eq]

theorem same_position_of_regular (h : Attained T U i t a) (k : Attained S V i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (hu : Regular T U ε) (hv : Regular S V ε) : X U i (t,a) = X V i (t,a) :=
  h.same_position k bg bg' (fun x => (hu.datum.initial x).trans (hv.datum.initial x).symm)

/-- At the initial slice the spacing is normalized to one on both graphs. -/
theorem same_spacing_of_regular (h : Attained T U i t a) (k : Attained S V i t a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (hu : Regular T U ε) (hv : Regular S V ε) :
    Interaction.spacing (X U i) (t,a) = Interaction.spacing (X V i) (t,a) := by
  have ht : 0 ≤ t := h.below.1
  rcases ht.eq_or_lt with he|ht'
  · subst t
    exact (bg.initial i (hu.datum.positive a)).2.2.trans (bg'.initial i (hv.datum.positive a)).2.2.symm
  · exact h.same_spacing k bg bg' (fun x => (hu.datum.initial x).trans (hv.datum.initial x).symm) ht'

/-- Comparison holds on the entire common past, including the initial point. -/
theorem same_before {t' : ℝ} (h : Attained T U i t a) (k : Attained S V i t' a)
    (bg : Background T U 1 K) (bg' : Background S V 1 K')
    (hu : Regular T U ε) (hv : Regular S V ε) (hs : s ∈ Icc 0 (min t t')) :
    X U i (s,a) = X V i (s,a) ∧
    Interaction.spacing (X U i) (s,a) = Interaction.spacing (X V i) (s,a) := by
  have h₁ := h.restrict bg (show s ∈ Icc 0 t from ⟨hs.1,hs.2.trans (min_le_left _ _)⟩)
  have h₂ := k.restrict bg' (show s ∈ Icc 0 t' from ⟨hs.1,hs.2.trans (min_le_right _ _)⟩)
  exact ⟨h₁.same_position_of_regular h₂ bg bg' hu hv,
    h₁.same_spacing_of_regular h₂ bg bg' hu hv⟩

end Attained
end MHDFourCusp.Regional
end
