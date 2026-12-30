import MHDFourCusp.GeneralAwayLabel
import MHDFourCusp.GeneralPlaneFormation
import MHDFourCusp.GeneralReserveRay

/-!
# A compact choice of the label neighborhood and the curvature scale
-/
set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 9800
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology
open PlaneRays (Background X α Profile)
open PlaneFlow (Below Point)
open Regional (Attained)
open Interaction (spacing graph)
open scoped ContDiff
variable {P : Type*} [TopologicalSpace P] [CompactSpace P]
    {b : P → ℝ} {φ : P → ℝ → State} {a τ : P → Family → ℝ}
    {c : PlaneBounds} {D : ℝ}

theorem labels_short (hb : ∀ p, b p ∈ fields) (hc : Continuous b)
    (hm : ∀ p, InitialTest (background (b p)) (φ p) (a p) (τ p))
    (hf : ∀ n, Continuous (jet (fun p => (hm p).profile) n)) (c : PlaneBounds)
    (hs : ∀ p x, c.D < |x| → φ p x = 0) (E : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i p,
      let u := timingData (hb p) (hm p) i
      ε^2 ≤ u.curvature/4 ∧ ∀ s y J, |y| ≤ c.A → |s-u.time ε| ≤ 1 →
        u.Spacing E ε s y J → J < ε^18 → y ∈ Icc (u.a₀-c.r) (u.a₀+c.r) := by
  obtain ⟨hd,ha,ht⟩ := c.scales
  have ad : c.D ≤ c.A := by linarith only [hd,ha]
  obtain ⟨η,K,hη,_,base⟩ := control hb hc hs hm hf (S := Icc (-c.A) c.A)
    isCompact_Icc (convex_Icc _ _) (Icc_subset_Icc (neg_le_neg ad) ad)
  refine eventually_all.mpr ?_
  intro i
  let d := fun p => timingData (hb p) (hm p) i
  have h := timing_continuous hb hc hs hm hf i
  have curv := Endpoint.curvature_cont (d := d) (timing_jets hb hc hs hm hf i).1
    (label_continuous hb hc hs hm hf i) h.1
  have sq := uniform_lt (f := fun z : ℝ × P => z.1^2) (continuous_fst.pow 2)
    ((curv.div_const 4).comp continuous_snd) (fun p => by
      simpa using div_pos (d p).curvature_pos (by norm_num : (0:ℝ)<4))
  have sh := Endpoint.short_label (d := d) (D := E) h.1 h.2.2.1 h.2.2.2.2
    (fun p => (base i p).1) hη c.positive.2.2.2.2.2.1
  filter_upwards [sq,sh] with ε good near p
  exact ⟨(good p).le,fun s y J hy => near p s y J (abs_le.mp hy)⟩

end MHDFourCusp.MHD.General
end
#print axioms MHDFourCusp.MHD.General.labels_short
