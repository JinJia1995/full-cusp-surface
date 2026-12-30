import MHDFourCusp.GeneralPlaneFormation
import MHDFourCusp.GeneralReserveRay

/-!
# Uniform spacing in a smooth physical subgraph

The solution above a lowered envelope can be different from the
initial four-strip construction. The comparison is made at the same
physical time and label, using the common initial datum.
-/
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 9000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneFlow (Below Point)
open PlaneRays (Profile Background X α)
open scoped ContDiff

variable {c : PlaneBounds} {b ε ρ l B : ℝ} {φ : ℝ → State}
  {R G T : ℝ → ℝ} {K : Set State} {U V : Profile}
  {d : Family → Localization.Profile} {t a x : Family → ℝ}
  {z : Point} {i : Family}

def Buffered (G : ℝ → ℝ) (ε : ℝ) (z : Point) : Prop :=
  0 ≤ z.1 ∧ z.1+ε^50/2 ≤ G z.2

theorem PlaneResult.range (h : PlaneResult b φ ε ρ c d t a x l R G U) (i : Family) :
    c.s < t i ∧ t i ≤ c.L/ε :=
  ⟨(h.actual.face i).late.trans_lt (h.actual.face i).interval.1,
    (h.actual.face i).top.symm.trans_le (h.actual.cap _)⟩

theorem PlaneResult.lowered (h : PlaneResult b φ ε ρ c d t a x l R G U)
    (he : 0 < ε) (small : ε^50/2 ≤ c.s) :
    ∃ T V, Patch b φ ε T V ∧ (∀ y, G y-ε^50/2 < T y) ∧
      (∀ z, Buffered G ε z → Below T z) := by
  let u := ε^50/2
  have pos : 0 < u := half_pos (pow_pos he 50)
  obtain ⟨j,hj⟩ := h.envelope.minimum.2
  have hl : u < l := small.trans_lt ((h.range j).1.trans_eq hj.symm)
  have f := h.envelope.graph
  have hw := c.positive.2.2.1
  obtain ⟨D,tail⟩ := f.tail
  have slope : PlaneFlow.Slope (fun y => G y-u) := by
    intro y w
    rw [sub_sub_sub_cancel_right]
    exact f.slope _ _
  obtain ⟨T,V,v,more⟩ := h.reach _ (f.smooth.sub contDiff_const) slope
    (fun w => sub_pos.mpr (hl.trans_le (f.bounds w).1))
    ⟨D,l-u,fun w hw => congrArg (· - u) (tail w hw)⟩
    (fun w => (sub_le_self _ pos.le).trans (f.bounds w).2)
    (fun i w hwall => (sub_le_self _ pos.le).trans_eq (f.plateau i w hwall))
    (fun i => (sub_lt_self _ pos).trans_eq (h.envelope.exactly hw.le i))
  exact ⟨T,V,v,more,fun z hz => ⟨hz.1,(le_sub_iff_add_le.mpr hz.2).trans_lt (more _)⟩⟩

theorem PlaneResult.reserve (h : PlaneResult b φ ε ρ c d t a x l R G U)
    (he : 0 < ε) (ray : RayReserve U c.A c.s ε B t)
    (patch : Patch b φ ε T V) (bg : Background (cap T c.L ε) V b K)
    (hz : Below T z) (keep : Below (cap T c.L ε) z)
    (inside : Buffered G ε z) (late : c.s ≤ z.1) (label : |α V i z| ≤ c.A) :
    ε*(|t i-z.1|+ε^50) ≤ 5*B*Bootstrap.J (X V) (α V) i z := by
  have f := h.envelope.graph
  have pos := half_pos (pow_pos he 50)
  have prior := h.prior T V patch G f.slope (fun w => (f.bounds w).2)
    (fun j y hy => (f.plateau j y hy).le) z hz _ pos inside.2 i label
  have before : z.1 < t i := by linarith only [pos,prior]
  have hit := (h.actual.face i).attained z.1 _ ⟨hz.1,before⟩ label
  obtain ⟨_,same⟩ := shared_spacing h.actual.background bg
    (fun y => (h.actual.patch.2.2.1 y).trans (patch.2.2.1 y).symm)
    keep (c.positive.2.1.trans_le late) hit
  have r := ray i _ _ late before label
  rw [same] at r
  rw [abs_of_pos (sub_pos.mpr before)]
  have cmp := mul_le_mul_of_nonneg_left
    (show t i-z.1+ε^50 ≤ 5*(t i-z.1) by linarith only [prior]) he.le
  linarith only [cmp,r]

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneResult.lowered
#print axioms MHDFourCusp.MHD.General.PlaneResult.reserve
