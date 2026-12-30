import MHDFourCusp.GeneralReferenceGap
import MHDFourCusp.GeneralAwayRays

/-!
# Spacing transfer to an arbitrary buffered classical patch
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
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

theorem PlaneResult.away_spacing (h : PlaneResult b φ ε ρ c d t a x l R G U)
    (he : 0 < ε) (ray : ∀ i u y, c.s ≤ u → u < t i → |y| ≤ c.A →
      ε^7 ≤ |X U i (u,y)-x i| → ε^18 ≤ Interaction.spacing (X U i) (u,y))
    (patch : Patch b φ ε T V) (bg : Background (cap T c.L ε) V b K)
    (hz : Below T z) (keep : Below (cap T c.L ε) z)
    (inside : Buffered G ε z) (late : c.s ≤ z.1) (label : |α V i z| ≤ c.A)
    (away : ε^7 ≤ |z.2-x i|) :
    ε^18 ≤ Bootstrap.J (X V) (α V) i z := by
  have f := h.envelope.graph
  have pos := half_pos (pow_pos he 50)
  have prior := h.prior T V patch G f.slope (fun w => (f.bounds w).2)
    (fun j y hy => (f.plateau j y hy).le) z hz _ pos inside.2 i label
  have before : z.1 < t i := by linarith only [pos,prior]
  have hit := (h.actual.face i).attained z.1 _ ⟨hz.1,before⟩ label
  obtain ⟨point,same⟩ := shared_spacing h.actual.background bg
    (fun y => (h.actual.patch.2.2.1 y).trans (patch.2.2.1 y).symm)
    keep (c.positive.2.1.trans_le late) hit
  rw [← same]
  exact ray i _ _ late before label (by rw [point]; exact away)

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.PlaneResult.away_spacing
