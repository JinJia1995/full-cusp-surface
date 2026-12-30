import MHDFourCusp.GeneralJetBound

/-!
# Integrating the order-two jet on a characteristic segment

Each integral refers to the fixed initial label of the physical
target. The leading source is computed on a straight ray. The
comparison does not require an ambient solution outside the graph.
-/

set_option autoImplicit false
set_option maxHeartbeats 510000
noncomputable section
namespace MHDFourCusp.MHD.General
open Set Filter Topology MeasureTheory Triple
open PlaneRays (Profile Background X α event)
open PlaneFlow (Below)
open PlaneEquations (Point pulled amplitude)
open Interaction (spacing graph)
open Bootstrap (q)
open scoped ContDiff Interval

namespace Triple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F G : Point → E} {t a r C : ℝ}

def integral (G : Point → E) (t a : ℝ) := ∫ s in (0:ℝ)..t, lift (0,1) G (s,a)

theorem integrable (hG : ContDiff ℝ ∞ G) (t a : ℝ) :
    IntervalIntegrable (fun s => lift (0,1) G (s,a)) volume 0 t := by
  have h : Continuous (lift (0,1) G) := continuous_iff_continuousAt.mpr
    fun _ => (lift_smooth _ hG.contDiffAt).continuousAt
  exact (h.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _

theorem integral_bound (ht : 0 ≤ t)
    (hF : ∀ s ∈ Icc 0 t, ∀ᶠ y in 𝓝 (s,a), ContDiffAt ℝ ∞ F y)
    (hG : ContDiff ℝ ∞ G)
    (hb : ∀ s ∈ Icc 0 t, ‖lift (0,1) (dir (1,0) F) (s,a) - r • lift (0,1) G (s,a)‖ ≤ C) :
    ‖lift (0,1) F (t,a) - lift (0,1) F (0,a) - r • integral G t a‖ ≤ C*t := by
  rw [integral,← intervalIntegral.integral_smul]
  exact time_compare ht hF ((integrable hG t a).smul r) hb

theorem fundamental (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (he : dir (1,0) F = G) (t a : ℝ) :
    integral G t a = lift (0,1) F (t,a) - lift (0,1) F (0,a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ (integrable hG t a)
  intro s _
  rw [← he]
  exact has_time (Eventually.of_forall fun _ => hF.contDiffAt)

end Triple

variable {T : ℝ → ℝ} {K : Set State} {U : Profile} {b : ℝ} {z : Point}

theorem smooth_ray (bg : Background T U b K) (hz : Below T z)
    (i : Family) {s : ℝ} (hs : s ∈ Icc 0 z.1) :
    ∀ᶠ y in 𝓝 (s,α U i z), ContDiffAt ℝ ∞ (amplitude i U (X U i)) y ∧
      ContDiffAt ℝ ∞ (spacing (X U i)) y ∧ ContDiffAt ℝ ∞ (pulled U (X U i)) y := by
  have ht := ((bg.velocity i).on_ray hz hs).2
  have hg : ContinuousAt (graph (X U i)) (s,α U i z) :=
    continuousAt_fst.prodMk_nhds ht.smooth.continuousAt
  have hy := bg.event_below i hz hs
  filter_upwards [ht.near,hg.eventually (bg.smooth _ hy),hg.eventually
    (bg.physical _ hy).near] with y hx hu hp
  have hd : ContDiffAt ℝ ∞ (graph (X U i)) y := contDiffAt_fst.prodMk hx.smooth
  have hj : ContDiffAt ℝ ∞ (spacing (X U i)) y := dir_smooth (0,1) hx.smooth
  exact ⟨hj.mul ((physical_wave_smooth i hu hp.admissible).comp y hd),hj,hu.comp y hd⟩

theorem smooth_sources {φ : ℝ → State} (hb : b ∈ fields) (h : PlaneProfile φ) (i : Family) :
    ContDiff ℝ ∞ (sourceV i ∘ free b φ i) ∧ ContDiff ℝ ∞ (sourceJ i ∘ free b φ i) ∧
      ContDiff ℝ ∞ (sourceU i ∘ free b φ i) := by
  have hs (y) := source_smooth i (z := free b φ i y) (background_oblique hb)
  have hf := free_smooth h b i
  exact ⟨contDiff_iff_contDiffAt.mpr fun y => (hs y).1.comp y hf.contDiffAt,
    contDiff_iff_contDiffAt.mpr fun y => (hs y).2.1.comp y hf.contDiffAt,
    contDiff_iff_contDiffAt.mpr fun y => (hs y).2.2.comp y hf.contDiffAt⟩

end MHDFourCusp.MHD.General
end
