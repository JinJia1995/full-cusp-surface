import MHDFourCusp.GeneralPlaneSeparation
import MHDFourCusp.GraphPaste
import MHDFourCusp.PlaneUniqueness

/-!
# Comparing attained characteristics at a common background

The two graphs may be unordered. On the coincidence interval the
inverse labels agree by uniqueness on the common past. Strict
interiority makes coincidence open, continuity makes it closed.
-/
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7400
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Below Point)
open PlaneRays (Profile Background X α Y event)
open Regional (Attained slope_continuous)

variable {T S : ℝ → ℝ} {U V : Profile} {b A t x y : ℝ} {K K' : Set State} {i : Family}

private theorem endpoint_ray_continuous (bg : Background T U b K) (h : Below T (t,x)) :
    Continuous (fun s : Icc 0 t => Y U i (t,x) s.val) :=
  (show ContinuousOn (Y U i (t,x)) (Icc 0 t) from
    fun _ hs => (bg.ray_ode i h hs).continuousAt.continuousWithinAt).restrict

theorem shared_end (bg : Background T U b K) (bg' : Background S V b K')
    (init : ∀ a, U (0,a) = V (0,a)) (h : Below T (t,x)) (k : Below S (t,y))
    (hα : α U i (t,x) = α V i (t,y)) : x = y := by
  let E := {s : Icc 0 t | Y U i (t,x) s.val = Y V i (t,y) s.val}
  have closed : IsClosed E := isClosed_eq (endpoint_ray_continuous bg h) (endpoint_ray_continuous bg' k)
  have eq : E = {s : Icc 0 t | s.val < S (Y U i (t,x) s.val)} := by
    ext s
    change Y U i (t,x) s.val = Y V i (t,y) s.val ↔ s.val < S (Y U i (t,x) s.val)
    constructor
    · intro e
      rw [e]
      exact (bg'.event_below i k s.property).2
    intro hs
    have hb : Below S (event U i (t,x) s.val) := ⟨s.property.1,hs⟩
    have he : α V i (event U i (t,x) s.val) = α V i (t,y) :=
      (bg.label_eq bg' (bg.event_below i h s.property) hb init i).symm.trans
        (((bg.velocity i).constant_label h s.property).trans hα)
    have atEnd : X V i (s.val,α V i (event U i (t,x) s.val)) = Y U i (t,x) s.val :=
      (bg'.velocity i).at_end hb
    rw [he] at atEnd
    exact atEnd.symm
  have opened : IsOpen E := by
    rw [eq]
    exact isOpen_lt continuous_subtype_val
      ((slope_continuous bg'.slope).comp (endpoint_ray_continuous bg h))
  have first : E.Nonempty :=
    ⟨⟨0,left_mem_Icc.mpr h.1⟩,((bg.velocity i).initial h).trans
      (hα.trans ((bg'.velocity i).initial k).symm)⟩
  letI : PreconnectedSpace (Icc (0:ℝ) t) :=
    isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have all := (show IsClopen E from ⟨closed,opened⟩).eq_univ first
  have last : (⟨t,right_mem_Icc.mpr h.1⟩ : Icc 0 t) ∈ E := all.symm ▸ mem_univ _
  exact ((bg.velocity i).at_end h).symm.trans (last.trans ((bg'.velocity i).at_end k))

theorem shared_spacing (bg : Background T U b K) (bg' : Background S V b K')
    (init : ∀ a, U (0,a) = V (0,a)) {z : Point} (hz : Below S z) (ht : 0 < z.1)
    (att : Attained T U i z.1 (α V i z)) :
    X U i (z.1,α V i z) = z.2 ∧
    Interaction.spacing (X U i) (z.1,α V i z) = Bootstrap.J (X V) (α V) i z := by
  have eq : X U i (z.1,α V i z) = z.2 :=
    shared_end bg bg' init att.below hz att.inverse
  have live : Below T z := by
    have h := att.below
    rw [eq] at h
    exact h
  have germ := bg'.chart_germ bg hz live ht (fun a => (init a).symm) i
  refine ⟨eq,?_⟩
  change Interaction.spacing (X U i) (z.1,α V i z) =
    Interaction.spacing (X V i) (z.1,α V i z)
  unfold Interaction.spacing
  rw [germ.fderiv_eq]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.shared_end
#print axioms MHDFourCusp.MHD.General.shared_spacing
